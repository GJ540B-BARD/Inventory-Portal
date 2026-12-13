# Signup verification options

Invento offers two registration verification methods:

## Free generated signup code

Choose **Generated code - Free** on the registration form, enter a valid Philippine mobile number, then select **Generate signup code**. Invento displays a six-digit code in the form. Enter it and select **Verify**.

This local signup check is not delivered to the phone and does not verify phone ownership. Use SMS verification if phone ownership must be confirmed. The free generated code expires after five minutes and allows five attempts.

## Optional SMS verification

Real SMS requires a Semaphore account, a valid API key, and credits; there is no reliable free API for sending carrier SMS.

1. Create/sign in to an account at [semaphore.co](https://semaphore.co/).
2. Obtain an API key from the account dashboard and ensure the account has credits and a registered sender name.
3. From the project root, copy `.env.example` to `.env`:

   ```powershell
   Copy-Item .env.example .env
   ```

4. Open `.env` and replace the placeholder with your API key. Keep `.env` private; it is ignored by Git. Never paste the key into source code, a screenshot, or chat.
5. Restart Reflex using the workspace's Python executable:

   ```powershell
   .\.venv\Scripts\python.exe -m reflex run
   ```

SMS codes are sent through Semaphore's dedicated `/api/v4/otp` endpoint, expire after five minutes, and allow five verification attempts. Requests are limited to one per minute and five per phone number per hour. The OTP route currently costs two Semaphore credits per SMS; check [Semaphore's API documentation](https://semaphore.co/docs) for current pricing.

If SMS is marked unavailable, the backend did not load `SEMAPHORE_API_KEY`; check `.env` and restart the backend. The free generated-code option remains available without Semaphore configuration.
