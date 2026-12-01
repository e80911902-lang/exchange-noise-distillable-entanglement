"""Reproduce Table 1 and maximize the loneliness for each of its final candidates."""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import floor

from verify import add_speed, core_intervals


def maximum_loneliness(speeds):
    """At a positive maximum two active branches have opposite slopes."""
    denominators = {a + b for a, b in combinations_with_replacement(speeds, 2)}
    best = Fraction(0)
    for d in denominators:
        for j in range(d // 2 + 1):
            distance = min(min(j*w % d, -j*w % d) for w in speeds)
            best = max(best, Fraction(distance, d))
    return best


def main():
    exceptions = []
    improvements = []
    for lower, upper in [(5, 8), (9, 12), (13, 18), (19, 30)]:
        triples = quadruples = largest = 0
        for n in range(lower, upper + 1):
            for r in range(1, n):
                if r == 2:
                    continue
                old = [w for w in range(1, n) if w not in (2, r)]
                intervals = core_intervals(n, {2, r})
                for u in range(n, 28 * (n - 1) // (n - 3) + 1):
                    triples += 1
                    with_u = add_speed(intervals, u, n)
                    longest = max(b - a for a, b in with_u)
                    for v in range(u + 1, floor(2 / (n * longest)) + 1):
                        quadruples += 1
                        largest = max(largest, v)
                        value = maximum_loneliness(old + [u, v])
                        excess = value - Fraction(1, n)
                        assert excess >= 0, (n, r, u, v, value)
                        if excess == 0:
                            exceptions.append((n, r, u, v))
                        else:
                            improvements.append((excess, (n, r, u, v), value))
        print(f'n={lower}..{upper}: {triples} triples, {quadruples} quadruples, '
              f'largest v={largest or "none"}')
    print('Equality:', exceptions)
    assert exceptions == [(8, 3, 11, 13)]
    excess, parameters, value = min(improvements)
    print(f'Smallest positive excess among {len(improvements)} candidates: '
          f'{excess} at {parameters} with L={value}')
    assert len(improvements) == 417
    assert (excess, parameters, value) == (Fraction(1, 184), (8, 6, 13, 18), Fraction(3, 23))


if __name__ == '__main__':
    main()
