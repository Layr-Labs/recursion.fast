import json
import shutil
import subprocess
import unittest
from pathlib import Path


FILTER = Path(__file__).resolve().parents[2] / '.yukon' / 'results-page.jq'


@unittest.skipUnless(shutil.which('jq'), 'requires jq')
class ResultsPageTests(unittest.TestCase):
    def apply_filter(self, page):
        return json.loads(subprocess.check_output(
            ['jq', '-f', str(FILTER)], input=json.dumps(page), text=True,
        ))

    def test_mixed_tracks_preserve_missing_presentation(self):
        other = {'id': 'unrelated'}
        track = {'presentation': {
            'participation': {'benchmarkRef': 'eigenlabs/recursion-fast/max-proof-size'},
            'results': {'kind': 'scalar'},
        }}
        page = self.apply_filter({'tracks': [other, track]})
        self.assertEqual(page['tracks'][0], other)
        readouts = page['tracks'][1]['presentation']['readouts']
        self.assertEqual([r['path'] for r in readouts], ['P_total_s', 'max_pi_bytes'])
        self.assertEqual(self.apply_filter(page), page)
