#!/usr/bin/env python3
"""Sandbox test failures retain their reason when a request has no proof or timing.

Runs without bubblewrap, the oracle service or a Linux host:
  python3 -I tests/harness/test_sandbox_reporting.py
"""
import contextlib
import importlib.util
import io
from pathlib import Path
import unittest
from unittest.mock import patch


spec = importlib.util.spec_from_file_location("sandbox_tests", Path(__file__).with_name("test_sandbox.py"))
sandbox_tests = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sandbox_tests)
from rfh.prover import Step  # noqa: E402


class SandboxReportingTests(unittest.TestCase):
    def report(self, result):
        output = io.StringIO()
        with patch.object(sandbox_tests, "FAILS", []) as failures, contextlib.redirect_stdout(output):
            sandbox_tests.check_late_writer(result)
        return output.getvalue(), failures

    def timed_result(self, stamps=(900, 1000)):
        result = Step()
        result.proof = b"".join(stamp.to_bytes(8, "little") for stamp in stamps)
        result.seconds = 0.02
        result.startup_s = 0.01
        result.kill_s = 0.001
        result.ended = "line"
        result.t_stop_ns = 1000
        return result

    def test_failed_request_without_timings_reports_original_error(self):
        result = Step()
        result.status = "the prover's sandbox did not die within 30 s of SIGKILL"
        result.log = "sandbox diagnostic\nsecond line"
        output, failures = self.report(result)
        self.assertEqual(len(failures), 1)
        self.assertTrue(output.startswith("FAIL "))
        self.assertIn(result.status, output)
        self.assertIn(f"stderr={result.log!r}", output)
        self.assertIn("seconds=None", output)
        self.assertIn("t_stop_ns=None", output)

    def test_stamps_at_or_before_stop_pass(self):
        output, failures = self.report(self.timed_result())
        self.assertEqual(failures, [])
        self.assertTrue(output.startswith("ok   "))

    def test_any_stamp_after_stop_fails_even_if_last_stamp_is_earlier(self):
        output, failures = self.report(self.timed_result((1001, 900)))
        self.assertEqual(len(failures), 1)
        self.assertTrue(output.startswith("FAIL "))

    def test_missing_proof_or_timings_fail_even_with_ok_status(self):
        for field, value in (("proof", None), ("proof", b""), ("proof", b"\0" * 7),
                             ("t_stop_ns", None), ("seconds", None)):
            with self.subTest(field=field, value=value):
                result = self.timed_result()
                setattr(result, field, value)
                output, failures = self.report(result)
                self.assertEqual(len(failures), 1)
                self.assertTrue(output.startswith("FAIL "))

    def test_failed_status_is_not_hidden_by_valid_proof_and_timings(self):
        result = self.timed_result()
        result.status = "timeout"
        result.log = "prover failed"
        output, failures = self.report(result)
        self.assertEqual(len(failures), 1)
        self.assertIn(result.status, output)
        self.assertIn(result.log, output)

    def test_reporting_failure_allows_later_checks_to_run(self):
        failed = Step()
        failed.status = "sandbox ended before the runner could track it"
        output = io.StringIO()
        with patch.object(sandbox_tests, "FAILS", []) as failures, contextlib.redirect_stdout(output):
            sandbox_tests.check_late_writer(failed)
            sandbox_tests.check_late_writer(self.timed_result())
        self.assertEqual(len(failures), 1)
        self.assertEqual([line[:5] for line in output.getvalue().splitlines()], ["FAIL ", "ok   "])


if __name__ == "__main__":
    unittest.main()
