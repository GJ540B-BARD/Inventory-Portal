import json
import os
import tempfile
import unittest
from unittest.mock import patch
from urllib.parse import parse_qs
from pathlib import Path

import inventoryportal.inventoryportal as app


class FakeResponse:
    status = 200

    def __init__(self, body):
        self.body = json.dumps(body).encode("utf-8")

    def __enter__(self):
        return self

    def __exit__(self, exc_type, exc_value, traceback):
        return False

    def read(self):
        return self.body


class SemaphoreOtpTests(unittest.TestCase):
    def test_loads_key_from_project_env_file(self):
        with tempfile.TemporaryDirectory() as temp_dir:
            env_path = Path(temp_dir) / ".env"
            env_path.write_text('SEMAPHORE_API_KEY="file-key"\n', encoding="utf-8")
            with patch.dict(os.environ, {"SEMAPHORE_API_KEY": ""}):
                self.assertEqual(app._load_semaphore_key(env_path), "file-key")

    def test_environment_key_takes_precedence_over_file(self):
        with tempfile.TemporaryDirectory() as temp_dir:
            env_path = Path(temp_dir) / ".env"
            env_path.write_text("SEMAPHORE_API_KEY=file-key\n", encoding="utf-8")
            with patch.dict(os.environ, {"SEMAPHORE_API_KEY": "process-key"}):
                self.assertEqual(app._load_semaphore_key(env_path), "process-key")

    def test_sends_formatted_philippine_number_to_otp_endpoint(self):
        response = FakeResponse([{"status": "Pending", "code": 123456}])
        with patch.object(app, "SEMAPHORE_KEY", "test-key"), \
                patch.object(app.urllib.request, "urlopen", return_value=response) as urlopen:
            result = app.send_sms("+639171234567", "123456")

        self.assertEqual(result, (True, ""))
        request = urlopen.call_args.args[0]
        self.assertEqual(request.full_url, "https://api.semaphore.co/api/v4/otp")
        payload = parse_qs(request.data.decode("utf-8"))
        self.assertEqual(payload["apikey"], ["test-key"])
        self.assertEqual(payload["number"], ["639171234567"])
        self.assertIn("{otp}", payload["message"][0])
        self.assertEqual(payload["code"], ["123456"])

    def test_rejects_failed_provider_status(self):
        response = FakeResponse([{"status": "Failed", "code": 123456}])
        with patch.object(app, "SEMAPHORE_KEY", "test-key"), \
                patch.object(app.urllib.request, "urlopen", return_value=response):
            sent, error = app.send_sms("+639171234567", "123456")

        self.assertFalse(sent)
        self.assertIn("rejected", error.lower())

    def test_requires_provider_key_without_making_request(self):
        with patch.object(app, "SEMAPHORE_KEY", ""), \
                patch.object(app.urllib.request, "urlopen") as urlopen:
            sent, error = app.send_sms("+639171234567", "123456")

        self.assertFalse(sent)
        self.assertIn("SEMAPHORE_API_KEY", error)
        urlopen.assert_not_called()


class RegistrationCodeTests(unittest.TestCase):
    def test_generates_six_digits_including_leading_zeroes(self):
        with patch.object(app.secrets, "randbelow", return_value=7):
            self.assertEqual(app.generate_signup_code(), "000007")

    def test_only_accepts_the_exact_six_digit_code(self):
        self.assertTrue(app.signup_code_matches("123456", "123456"))
        self.assertFalse(app.signup_code_matches("123456", "123457"))
        self.assertFalse(app.signup_code_matches("123456", "12345"))
        self.assertFalse(app.signup_code_matches("123456", "12٣456"))


class SellerVerificationProgressTests(unittest.TestCase):
    def test_progress_tracks_uploaded_documents_and_review_status(self):
        self.assertEqual(app.seller_verification_progress("unsubmitted", {}), 0)
        self.assertEqual(
            app.seller_verification_progress("unsubmitted", {"id_type": "Passport", "front": "front.jpg"}),
            35)
        self.assertEqual(
            app.seller_verification_progress(
                "pending", {"id_type": "Passport", "front": "front.jpg", "back": "back.jpg", "selfie": "selfie.jpg"}),
            80)
        self.assertEqual(app.seller_verification_progress("rejected", {}), 50)
        self.assertEqual(app.seller_verification_progress("verified", {}), 100)


class SellerTermsAcceptanceTests(unittest.TestCase):
    def test_accepting_terms_keeps_seller_session_for_any_verification_status(self):
        state = app.State(_reflex_internal_init=True)
        username = "terms_seller"
        with tempfile.TemporaryDirectory() as temp_dir:
            with patch.object(app.shared_store, "DB_PATH", Path(temp_dir) / "shared.sqlite3"):
                state.reg_first, state.reg_last = "Taylor", "Seller"
                state.reg_shop, state.reg_user = "Taylor Tech", username
                state.reg_phone, state.reg_type = "9171234567", "seller"
                state.reg_verification_method = "generated"
                state.reg_generated_code_verified = True
                state.reg_pass = state.reg_pass2 = "test-pass-123"
                state.start_register()

                for status in ("unsubmitted", "pending", "rejected", "verified"):
                    with app.shared_store.edit(state._shared_data_snapshot()) as (data, _):
                        data["verifs"][username]["status"] = status

                    state.logged_in = False
                    state.show_terms = True
                    state.terms_view = False
                    state.accept_terms(True)

                    self.assertTrue(state.logged_in)
                    self.assertEqual(state.current_user, username)
                    self.assertTrue(state.is_seller)
                    self.assertFalse(state.show_terms)
                    self.assertEqual(state.seller_status, status)
                    self.assertIsNone(state.accept_terms(True))

                stored, _ = app.shared_store.load(state._shared_data_snapshot())
                self.assertIn(username, stored["users"])
                self.assertTrue(stored["terms_accepted"][username])
                state.auth_user, state.auth_pass = username, "test-pass-123"
                state.do_auth()
                self.assertTrue(state.logged_in)
                self.assertFalse(state.show_terms)

    def test_customer_acceptance_persists_across_refresh_and_login(self):
        state = app.State(_reflex_internal_init=True)
        username = "customer_user"
        original_profile = dict(state.profiles[username])

        with tempfile.TemporaryDirectory() as temp_dir:
            with patch.object(app.shared_store, "DB_PATH", Path(temp_dir) / "shared.sqlite3"):
                state.current_user = username
                state.logged_in = True
                state.show_terms = True
                state.terms_view = False
                state.accept_terms(True)

                self.assertTrue(state.logged_in)
                self.assertEqual(state.current_user, username)
                self.assertTrue(state.is_customer)
                self.assertEqual(state.profiles[username], original_profile)
                stored, _ = app.shared_store.load(state._shared_data_snapshot())
                self.assertTrue(stored["terms_accepted"][username])

                refreshed = app.State(_reflex_internal_init=True)
                refreshed._refresh_shared_data()
                self.assertTrue(refreshed._terms_accepted[username])
                refreshed.auth_user, refreshed.auth_pass = username, "cust123"
                refreshed.do_auth()
                self.assertTrue(refreshed.logged_in)
                self.assertEqual(refreshed.current_user, username)
                self.assertFalse(refreshed.show_terms)

    def test_missing_account_error_does_not_clear_existing_session(self):
        state = app.State(_reflex_internal_init=True)
        state.current_user = "missing_seller"
        state.show_terms = True
        state.logged_in = True

        with tempfile.TemporaryDirectory() as temp_dir:
            with patch.object(app.shared_store, "DB_PATH", Path(temp_dir) / "shared.sqlite3"):
                state.accept_terms(True)

        self.assertTrue(state.logged_in)
        self.assertEqual(state.current_user, "missing_seller")
        self.assertTrue(state.show_terms)


class SharedStoreCompatibilityTests(unittest.TestCase):
    def test_legacy_payload_defaults_terms_acceptance(self):
        self.assertEqual(app.shared_store._normalize({"users": {}})["terms_accepted"], {})


if __name__ == "__main__":
    unittest.main()
