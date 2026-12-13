"""Apply the rf-l66 regularized cost fit to the two deployed shapes.

Run python3 -B tools/expect66.py in the entry directory. Prices are
assumptions informed by the seven official results, the older large
commitment measurement and five competitor controls. The fit cannot
identify the individual operation costs from two ladder changes.
"""
import argparse
from expect65 import NEW as BEFORE, trials
from expect63 import costs, model, RATE

AFTER = [BEFORE[0], (16, 6, 512, 64, 13), *BEFORE[2:]]
BASE_MS = 6505.886


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--transform', type=float, default=.05616,
                        help='milliseconds per million word butterflies')
    parser.add_argument('--hash', type=float, default=4.56467,
                        help='milliseconds per million commitment permutations')
    parser.add_argument('--overhead', type=float, default=0.,
                        help='additional stream overhead in milliseconds')
    a = parser.parse_args()
    old_h, old_t = costs(BEFORE)
    new_h, new_t = costs(AFTER)
    def grinds(g):
        return trials([16, 15, 14, 13], [15, g, 14, 14], 19, 5)
    h, t, g = old_h - new_h, old_t - new_t, grinds(15) - grinds(14)
    assert (h, t, g) == (393216, 27262976, 16384)
    mean, _, _, cov = model.evaluate('unchanged B policy', model.policy(model.F))
    gross = 16e-6 * (h*a.hash + t*a.transform + g*4.91763)
    cost = (16 * ((4083-3892)*.05365/100 + (4176-4013)*.02952/100
                  + (2918092-2889248)*.19723/28780.12 + .00062)
            + (391-639)*1.28294/200 + a.overhead)
    print('P17S per child, saved hashes, word butterflies, trials', h, t, g)
    print('stream ms, gross %.3f extra %.3f net %.3f' % (gross, cost, gross-cost))
    for name, ms in [('rf-l65', BASE_MS), ('rf-l66', BASE_MS-gross+cost)]:
        print('%s P %.6f bytes %.4f E[score] %.2f' %
              (name, ms/1000, mean, ms*mean/1000 + cov*1000/RATE))
    print('gain %.2f points, 2500 requires %.3f ms' %
          ((gross-cost)*mean/1000, 2500000/mean))


if __name__ == '__main__':
    main()
