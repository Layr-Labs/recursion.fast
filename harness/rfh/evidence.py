"""Identity measurements for the certificate and benchmark receipts."""
import hashlib
import re
import subprocess


def file_sha256(path):
    with open(path, "rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def badge_digest(record):
    value = record.get("verify") if isinstance(record, dict) else None
    return value if isinstance(value, str) and re.fullmatch(r"[0-9a-f]{64}", value) else None


def solution_identity(entry, repository):
    """Measure the selected directory in the solution checkout at the point of use."""
    git = ["git", "-C", str(entry)]
    prefix, commit, tree = subprocess.check_output(
        git + ["rev-parse", "--show-prefix", "HEAD", "HEAD:./"], text=True, timeout=15).splitlines()
    if not re.fullmatch(r"submissions/(final|every)/", prefix):
        raise ValueError("Solution entry is outside the track directories.")
    if not all(re.fullmatch(r"[0-9a-f]{40}", value) for value in (commit, tree)):
        raise ValueError("Solution has an invalid commit or tree ID.")
    if subprocess.check_output(git + ["status", "--porcelain", "--untracked-files=all", "--ignored=matching",
                                      "--", "."], text=True, timeout=15):
        raise ValueError("Solution entry differs from its commit.")
    return {"repository": repository, "commit": commit, "tree": tree, "path": prefix.rstrip("/")}
