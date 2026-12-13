"use strict";

const crypto = require("node:crypto");
const nodemailer = require("nodemailer");
const { initializeApp } = require("firebase-admin/app");
const { getFirestore, Timestamp } = require("firebase-admin/firestore");
const { defineSecret } = require("firebase-functions/params");
const { onRequest } = require("firebase-functions/v2/https");

initializeApp();

const OTP_API_SECRET = defineSecret("OTP_API_SECRET");
const GMAIL_USER = defineSecret("OTP_GMAIL_USER");
const GMAIL_APP_PASSWORD = defineSecret("OTP_GMAIL_APP_PASSWORD");
const GMAIL_FROM = defineSecret("OTP_GMAIL_FROM");
const REGION = "asia-southeast1";
const CODE_TTL_MS = 10 * 60 * 1000;
const SEND_COOLDOWN_MS = 60 * 1000;
const MAX_SENDS_PER_HOUR = 5;
const MAX_VERIFY_ATTEMPTS = 5;

function digest(value) {
  return crypto.createHash("sha256").update(value).digest("hex");
}

function otpDigest(email, challengeId, code, secret) {
  return crypto.createHmac("sha256", secret)
    .update(`${email}\0${challengeId}\0${code}`)
    .digest("hex");
}

function safeEqual(left, right) {
  const a = Buffer.from(left || "");
  const b = Buffer.from(right || "");
  return a.length === b.length && crypto.timingSafeEqual(a, b);
}

function authorized(req) {
  const supplied = (req.get("authorization") || "").replace(/^Bearer\s+/i, "");
  const expected = OTP_API_SECRET.value();
  return expected.length >= 32 && safeEqual(supplied, expected);
}

function parseBody(req, res) {
  if (req.method !== "POST") {
    res.status(405).json({ ok: false, error: "POST is required." });
    return null;
  }
  if (!authorized(req)) {
    res.status(401).json({ ok: false, error: "The verification service rejected this request." });
    return null;
  }
  if (!req.body || typeof req.body !== "object" || Array.isArray(req.body)) {
    res.status(400).json({ ok: false, error: "Invalid request." });
    return null;
  }
  return req.body;
}

function validateIdentity(email, challengeId) {
  return typeof email === "string" &&
    /^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email) &&
    typeof challengeId === "string" &&
    /^[A-Za-z0-9_-]{24,100}$/.test(challengeId);
}

function references(email, challengeId) {
  const emailHash = digest(email.toLowerCase());
  const challengeKey = digest(`${emailHash}\0${challengeId}`);
  const db = getFirestore();
  return {
    emailHash,
    challenge: db.collection("emailOtpChallenges").doc(challengeKey),
    rate: db.collection("emailOtpRateLimits").doc(emailHash),
  };
}

exports.sendEmailOtp = onRequest(
  {
    region: REGION,
    secrets: [OTP_API_SECRET, GMAIL_USER, GMAIL_APP_PASSWORD, GMAIL_FROM],
    timeoutSeconds: 30,
  },
  async (req, res) => {
    const body = parseBody(req, res);
    if (!body) return;
    const email = String(body.email || "").trim().toLowerCase();
    const challengeId = body.challengeId;
    if (!validateIdentity(email, challengeId)) {
      return res.status(400).json({ ok: false, error: "Enter a valid email address." });
    }

    const { emailHash, challenge, rate } = references(email, challengeId);
    const now = Date.now();
    const secret = OTP_API_SECRET.value();
    const code = crypto.randomInt(0, 1000000).toString().padStart(6, "0");
    let rateError = "";
    await getFirestore().runTransaction(async (transaction) => {
      const snapshot = await transaction.get(rate);
      const recent = (snapshot.data()?.sentAt || []).filter((time) => now - time < 60 * 60 * 1000);
      const lastSentAt = recent[recent.length - 1] || 0;
      if (now - lastSentAt < SEND_COOLDOWN_MS) {
        rateError = "Wait one minute before requesting another email code.";
        return;
      }
      if (recent.length >= MAX_SENDS_PER_HOUR) {
        rateError = "Too many email codes requested. Try again in an hour.";
        return;
      }
      transaction.set(rate, {
        sentAt: [...recent, now],
        expiresAt: Timestamp.fromMillis(now + 24 * 60 * 60 * 1000),
      });
      transaction.set(challenge, {
        emailHash,
        codeHash: otpDigest(email, challengeId, code, secret),
        expiresAt: Timestamp.fromMillis(now + CODE_TTL_MS),
        attempts: 0,
        used: false,
      });
    });
    if (rateError) return res.status(429).json({ ok: false, error: rateError });

    const sender = GMAIL_FROM.value() || GMAIL_USER.value();
    const transporter = nodemailer.createTransport({
      service: "gmail",
      auth: { user: GMAIL_USER.value(), pass: GMAIL_APP_PASSWORD.value() },
    });
    try {
      await transporter.sendMail({
        from: sender,
        to: email,
        subject: "Your Invento verification code",
        text: `Your Invento email verification code is ${code}. It expires in 10 minutes.\n\nIf you did not request this, you can ignore this email.`,
      });
      return res.status(200).json({ ok: true });
    } catch (error) {
      await challenge.delete();
      console.error("Email OTP delivery failed:", error?.code || "unknown");
      return res.status(502).json({
        ok: false,
        error: "Gmail could not deliver the verification email. Check the Firebase email secrets.",
      });
    }
  },
);

exports.verifyEmailOtp = onRequest(
  {
    region: REGION,
    secrets: [OTP_API_SECRET],
    timeoutSeconds: 15,
  },
  async (req, res) => {
    const body = parseBody(req, res);
    if (!body) return;
    const email = String(body.email || "").trim().toLowerCase();
    const challengeId = body.challengeId;
    const code = String(body.code || "").trim();
    if (!validateIdentity(email, challengeId) || !/^\d{6}$/.test(code)) {
      return res.status(400).json({ ok: false, error: "Enter the 6-digit email code." });
    }

    const { emailHash, challenge } = references(email, challengeId);
    const now = Date.now();
    const secret = OTP_API_SECRET.value();
    let outcome = { ok: false, status: 400, error: "The email code is invalid or expired." };
    await getFirestore().runTransaction(async (transaction) => {
      const snapshot = await transaction.get(challenge);
      const data = snapshot.data();
      const expiresAt = data?.expiresAt?.toMillis?.() || 0;
      if (!data || data.emailHash !== emailHash || data.used || expiresAt <= now) {
        if (snapshot.exists && expiresAt <= now) transaction.delete(challenge);
        return;
      }
      if (data.attempts >= MAX_VERIFY_ATTEMPTS) {
        outcome = { ok: false, status: 429, error: "Too many attempts. Request a new email code." };
        return;
      }
      const candidate = otpDigest(email, challengeId, code, secret);
      if (!safeEqual(data.codeHash, candidate)) {
        const attempts = data.attempts + 1;
        transaction.update(challenge, { attempts });
        outcome = {
          ok: false,
          status: attempts >= MAX_VERIFY_ATTEMPTS ? 429 : 400,
          error: attempts >= MAX_VERIFY_ATTEMPTS
            ? "Too many attempts. Request a new email code."
            : "The email code is incorrect.",
        };
        return;
      }
      transaction.update(challenge, { used: true, usedAt: now });
      outcome = { ok: true, status: 200 };
    });
    return res.status(outcome.status).json(outcome);
  },
);
