import re
from bisect import bisect_left
from functools import lru_cache
from pathlib import Path

import expect61 as model


def fit(lengths):
    distributions = [[(size, mass) for size, mass in level if mass > 1e-8] for level in model.LEVELS]

    @lru_cache(None)
    def solve(index, remaining):
        cost = 45 * model.PAIRED[index] / 1e6
        total = 0
        target = 0
        for size, mass in distributions[index]:
            if size > remaining:
                break
            if index == 2:
                used = lengths[-1] - remaining + size
                final = 14767 + lengths[bisect_left(lengths, used)]
                value = final + max(0, final - 73092) ** 2 / 512
            else:
                value = solve(index + 1, remaining - size)[0]
            if value == float('inf') or (total and value * total > cost):
                break
            cost += mass * value
            total += mass
            target = size
        return (cost / total, target) if total else (float('inf'), 0)

    states = {lengths[-1]}
    for index, distribution in enumerate(distributions):
        following = set()
        runs = []
        for remaining in sorted(states):
            target = solve(index, remaining)[1]
            assert target
            if not runs or target != runs[-1][1]:
                runs.append((remaining, target))
            following.update(remaining - size for size, _ in distribution if size <= target)
        yield runs
        states = following


if __name__ == '__main__':
    root = Path(__file__).resolve().parents[1]
    model.LEVELS[0] = model.geometry(23, 35, 228)
    lengths, limits = model.policy(root)
    rust = (root / 'prover/crates/r3core/src/open6.rs').read_text()
    for index, runs in enumerate(fit(lengths)):
        if index == 0:
            assert runs == [(58581, limits[0](58581))]
        else:
            table = rust.split(f'const L{index}:')[1].split('= &[')[1].split('];')[0]
            assert runs == [(int(start), int(bound)) for start, bound in re.findall(r'\((\d+), (\d+)\)', table)]
        print('level', index, 'runs', len(runs), 'first', runs[0], 'last', runs[-1])
    model.evaluate('C80', (lengths, limits))
