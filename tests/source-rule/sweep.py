#!/usr/bin/env python3
"""The keyword sweep of the source rule.

  python3 -I tests/source-rule/sweep.py SOURCE_RULE.py TOKENS.txt REVIEWED.txt
  python3 -I tests/source-rule/sweep.py --configs SOURCE_RULE.py CONFIGS.txt REVIEWED_CONFIGS.txt

TOKENS.txt is `scripts/TokenSweep.lean`'s output (the token table of the allowed import closure).
Every keyword-like token (a word, a `#`-word, a word ending in `%`) must be rejected by
SOURCE_RULE.py (a file holding the token alone has a finding) or be listed in REVIEWED.txt (one
token per line, `--` comments allowed). Exit 1, naming the tokens, if one is neither; reviewed
tokens no longer in the table are reported, not failed.

With `--configs`, CONFIGS.txt is `tests/source-rule/ConfigSweep.lean`'s output: `(config := …)` and
every `field` line's field as a configuration item (`(FIELD := …)`) must be refused by
SOURCE_RULE.py, and every other line but `data` must be listed in REVIEWED_CONFIGS.txt
(`tests/source-rule/reviewed-configs.txt`); exit 1, naming the lines, if one is neither."""
import importlib.util, re, sys

def configs(sr, path, reviewed):
    ok = {l.strip() for l in open(reviewed, encoding="utf-8") if l.strip() and not l.startswith("--")}
    refused = lambda f: bool(sr.findings(f"example : True := by linarith ({f} := x)\n"))  # noqa: E731
    lines = open(path, encoding="utf-8").read().splitlines()
    bad = [] if refused("config") else ["(config := …) not refused"]
    bad += [l for l in lines if not l.startswith("data ") and l not in ok
            and not (l.startswith("field ") and refused(l.split()[2]))]
    print(f"sweep --configs: {len(lines)} evaluated types, {len(bad)} neither refused nor reviewed")
    for l in bad:
        print(f"sweep --configs: UNREVIEWED {l}")
    return 1 if bad else 0

def main():
    cfg = sys.argv[1] == "--configs"
    rule, tokens, reviewed = sys.argv[1 + cfg:4 + cfg]
    spec = importlib.util.spec_from_file_location("source_rule", rule)
    sr = importlib.util.module_from_spec(spec); spec.loader.exec_module(sr)
    if cfg:
        return configs(sr, tokens, reviewed)
    words = sorted({t for t in open(tokens, encoding="utf-8").read().split("\n")
                    if re.fullmatch(r"#?[A-Za-z_][A-Za-z0-9_'!?.]*%?", t)})
    ok = {l.split("--")[0].strip() for l in open(reviewed, encoding="utf-8")} - {""}
    rejected = [w for w in words if sr.findings(w + "\n")]
    unreviewed = [w for w in words if w not in rejected and w not in ok]
    gone = sorted(ok - set(words))
    print(f"sweep: {len(words)} keyword tokens: {len(rejected)} rejected by the source rule, "
          f"{len(words) - len(rejected) - len(unreviewed)} reviewed, {len(unreviewed)} unreviewed")
    if gone:
        print(f"sweep: reviewed but no longer in the table: {' '.join(gone)}")
    if unreviewed:
        print(f"sweep: UNREVIEWED keywords (ban them in scripts/source-rule.py, or review and list "
              f"them in {reviewed}): {' '.join(unreviewed)}")
        return 1
    return 0

if __name__ == "__main__":
    sys.exit(main())
