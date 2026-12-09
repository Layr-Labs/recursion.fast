"""Local source contract checks; these do not prove GitHub admission or execution."""
import json
import os
from pathlib import Path
import re
import shlex
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
WORKFLOWS = ROOT / '.github/workflows'
TRACK_KEYS = {
    'final-proof-size': 'final',
    'max-proof-size': 'every',
}


class WorkflowBoundaryTests(unittest.TestCase):
    def test_callers_preserve_yukon_identity_and_pin_one_executor(self):
        pins = set()
        metadata = json.loads((ROOT / 'benchmark.json').read_text())
        self.assertCountEqual([track['name'] for track in metadata['tracks']], TRACK_KEYS)
        for track in metadata['tracks']:
            key = TRACK_KEYS[track['name']]
            self.assertEqual(track['editablePaths'], [f'submissions/{key}'])
            self.assertEqual(track['benchmarkCommand'], ['bash', '.yukon/run.sh', key])
            self.assertEqual(track['runner']['workflow'], f'benchmark-{key}.yml')
            caller = (WORKFLOWS / track['runner']['workflow']).read_text()
            pins.add(re.search(r'uses: Layr-Labs/recursion.fast/.github/workflows/benchmark-runner.yml@([0-9a-f]{40})\n', caller)[1])
            self.assertIn('workflow_dispatch:', caller)
            self.assertIn('workflow_call:', caller)
            self.assertIn(f'track: {key}\n', caller)
            self.assertIn('solution_sha: ${{ github.sha }}', caller)
            self.assertIn('solution_repository: ${{ github.repository }}', caller)
            self.assertNotIn('runs-on:', caller)
            self.assertNotIn('run:', caller)
            self.assertEqual(track['scorePath'], f'.yukon/{key}-score.json')
            self.assertEqual(track['runner']['scoreArtifactName'], f'benchmark-score-{key}')
        self.assertEqual(len(pins), 1)
        pin = pins.pop()
        pinned = subprocess.check_output(['git', 'show', f'{pin}:.github/workflows/benchmark-runner.yml'], cwd=ROOT, text=True)
        self.assertEqual(pinned, (WORKFLOWS / 'benchmark-runner.yml').read_text())
        pr = (WORKFLOWS / 'test-pr-workflow.yml').read_text()
        for track in ('final', 'every'):
            self.assertIn(f'uses: ./.github/workflows/benchmark-{track}.yml', pr)
        self.assertNotIn('concurrency:', pr)

    def test_pareto_input_reaches_trusted_executor_and_pr_requires_valid_final(self):
        schema = ("      yukon_evaluation:\n"
                  "        description: Yukon Pareto evaluation policies and requested fields\n"
                  "        required: false\n        type: string\n        default: \"\"\n")
        for track in ('final', 'every'):
            caller = (WORKFLOWS / f'benchmark-{track}.yml').read_text()
            self.assertEqual(caller.count(schema), 2)  # Dispatch and reusable call.
            self.assertIn('      yukon_evaluation: ${{ inputs.yukon_evaluation }}\n', caller)
        executor = (WORKFLOWS / 'benchmark-runner.yml').read_text()
        self.assertEqual(executor.count(schema), 1)
        benchmark = executor.split('      - name: Certify, verify proofs and measure\n')[1].split('      - name:')[0]
        self.assertIn('          YUKON_EVALUATION: ${{ inputs.yukon_evaluation }}\n', benchmark)
        self.assertIn('        working-directory: trusted\n', benchmark)
        check_name = 'Require a valid final score for PR checks'
        guard = executor.split(f'      - name: {check_name}\n')[1].split('      - name:')[0]
        self.assertIn("        if: github.event_name == 'pull_request' && inputs.track == 'final'\n", guard)
        self.assertIn('        working-directory: trusted\n', guard)
        self.assertLess(executor.index('Certify, verify proofs and measure'), executor.index(check_name))
        self.assertLess(executor.index(check_name), executor.index('Package score for Yukon'))
        command = shlex.split(guard.split('        run: ')[1].strip())
        self.assertEqual(command, ['jq', '-e', '.valid == true and (.scores | type == "array" and length == 3)',
                                   '.yukon/final-score.json'])
        with tempfile.TemporaryDirectory() as tmp:
            score = Path(tmp) / '.yukon/final-score.json'
            score.parent.mkdir()
            for payload, valid in (({'valid': True, 'scores': [100, 1, 100]}, True),
                                   ({'valid': False, 'scores': None, 'reason': 'reject'}, False),
                                   ({'score': 100}, False), ({'valid': True, 'scores': [1, 2]}, False)):
                score.write_text(json.dumps(payload))
                result = subprocess.run(command, cwd=tmp, capture_output=True, timeout=5)
                self.assertEqual(result.returncode == 0, valid, payload)
        pr = (WORKFLOWS / 'test-pr-workflow.yml').read_text()
        self.assertIn('runs-on: ubuntu-24.04', pr)
        self.assertIn('fetch-depth: 0', pr)  # git show of pinned commits works in adapter CI.
        self.assertIn('python3 -m unittest discover -s tests/yukon', pr)
        self.assertIn('yukon_evaluation: \'{"policies":{"scoring":null,"validity":null},"fields":{"scores":true,"validity":true}}\'', pr)

    def test_solution_validation_needs_no_remote_after_checkout(self):
        executor = (WORKFLOWS / 'benchmark-runner.yml').read_text()
        sparse = re.search(r'^\s+sparse-checkout: (.+)$', executor, re.M)
        configured_pattern = sparse[1].replace('${{ inputs.track }}', 'final') if sparse else None
        fetch_filter = re.search(r'^\s+filter: (.+)$', executor, re.M)
        configured_filter = fetch_filter[1] if fetch_filter else ('blob:none' if sparse else None)
        # The pinned checkout action infers blob:none from sparse-checkout.
        with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
            root = Path(tmp)
            env = dict(os.environ, GIT_CONFIG_NOSYSTEM='1', GIT_CONFIG_GLOBAL='/dev/null',
                       GIT_TERMINAL_PROMPT='0')

            def git(*args, cwd=root, check=True):
                return subprocess.run(
                    ['git', '-c', 'core.hooksPath=/dev/null', '-c', 'commit.gpgsign=false',
                     *map(str, args)], cwd=cwd, env=env, check=check,
                    capture_output=True, text=True, timeout=20)

            source = root / 'source'
            git('init', source)
            (source / '.gitignore').write_text('logs/\n')
            (source / 'submissions/final').mkdir(parents=True)
            (source / 'submissions/final/proof.lean').write_text('-- inert fixture\n')
            git('add', '.', cwd=source)
            git('-c', 'user.name=Fixture', '-c', 'user.email=fixture@localhost',
                'commit', '-m', 'fixture', cwd=source)
            git('config', 'uploadpack.allowFilter', 'true', cwd=source)
            ignore_blob = git('rev-parse', 'HEAD:.gitignore', cwd=source).stdout.strip()
            for name, pattern, filter_spec in (
                    ('regression', '/submissions/final/', 'blob:none'),
                    ('configured', configured_pattern, configured_filter)):
                with self.subTest(checkout=name):
                    checkout = root / name
                    options = [f'--filter={filter_spec}'] if filter_spec else []
                    git('clone', '--no-checkout', '--depth=1', *options, source.as_uri(), checkout)
                    if pattern:
                        git('sparse-checkout', 'set', '--no-cone', pattern, cwd=checkout)
                    git('checkout', '--force', 'HEAD', cwd=checkout)
                    git('remote', 'set-url', 'origin', (root / 'unavailable.git').as_uri(), cwd=checkout)
                    status_args = ('status', '--porcelain', '--untracked-files=all', '--', 'submissions/final')
                    result = git(*status_args, cwd=checkout, check=False)
                    if name == 'regression':
                        self.assertNotEqual(result.returncode, 0)
                        self.assertIn(f'could not fetch {ignore_blob}', result.stderr)
                        continue
                    self.assertEqual(result.returncode, 0, result.stderr)
                    self.assertEqual(result.stdout, '')
                    (checkout / 'submissions/final/proof.lean').write_text('-- modified\n')
                    (checkout / 'submissions/final/extra.lean').write_text('-- untracked\n')
                    dirty = git(*status_args, cwd=checkout).stdout
                    self.assertIn(' M submissions/final/proof.lean', dirty)
                    self.assertIn('?? submissions/final/extra.lean', dirty)

    def test_executor_separates_trusted_and_solution_revisions(self):
        executor = (WORKFLOWS / 'benchmark-runner.yml').read_text()
        pin = re.search(r'RF_HARNESS_COMMIT: ([0-9a-f]{40})\n', executor)[1]
        self.assertIn(f'ref: {pin}\n', executor)
        self.assertIn('group: recursion-amd-zen4-r7a', executor)
        self.assertIn('labels: recursion-amd-zen4-r7a', executor)
        self.assertIn('"$SOLUTION_SHA" == "$GITHUB_SHA"', executor)
        self.assertIn('"$SOLUTION_REPOSITORY" == "$GITHUB_REPOSITORY"', executor)
        self.assertLess(executor.index('Validate immutable caller inputs'), executor.index('uses: actions/checkout@'))
        self.assertLess(executor.index('Prepare private organiser'), executor.index('Checkout solution as data'))
        for field in ('persist-credentials', 'submodules', 'lfs'):
            self.assertEqual(executor.count(f'{field}: false'), 2)
        self.assertNotIn('working-directory: solution', executor)
        self.assertNotIn('sudo ', executor)
        self.assertNotIn('secrets: inherit', executor)
        self.assertIn('benchmark-score-${{ inputs.track }}', executor)
        self.assertIn('include-hidden-files: true', executor)
        self.assertIn('if-no-files-found: error', executor)
        self.assertIn('--solution "$GITHUB_WORKSPACE/solution"', executor)
        self.assertIn("if: ${{ always() && steps.caller.outcome == 'success' }}", executor)
        self.assertIn('Remove private job state\n        if: always()', executor)
        for path in ('.yukon/benchmark.py', '.yukon/ci-setup.sh', 'harness/rfh/bench.py', 'harness/season.toml'):
            self.assertEqual(subprocess.check_output(['git', 'show', f'{pin}:{path}'], cwd=ROOT), (ROOT / path).read_bytes())


if __name__ == '__main__':
    unittest.main()
