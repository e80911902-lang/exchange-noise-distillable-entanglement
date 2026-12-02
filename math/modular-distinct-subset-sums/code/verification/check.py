"""Exact finite checks for the modular one-third problem. Python standard library."""

from fractions import Fraction
from math import prod


def extend(sums, value, modulus):
    mask = (1 << modulus) - 1
    shifted = ((sums << value) & mask) | (sums >> (modulus - value))
    if sums & shifted:
        return None
    return sums | shifted


def counterexample_count(n, missing):
    modulus = 2**n + missing
    largest = (modulus - 1) // 3

    def visit(first, left, sums):
        if left == 0:
            return 1
        total = 0
        for value in range(first, largest - left + 2):
            extended = extend(sums, value, modulus)
            if extended is not None:
                total += visit(value + 1, left - 1, extended)
        return total

    return visit(1, n, 1)


def main():
    tail = prod(1 + Fraction(33, 20 * 2**j) for j in range(3, 8))
    lower = Fraction(29, 20)
    assert tail > lower
    assert Fraction(113, 80) ** 2 < 2
    assert 12 * lower**2 > 25
    assert Fraction(17, 10) ** 2 < 3
    assert Fraction(19, 10) ** 2 < 2 + Fraction(17, 10)
    assert Fraction(17, 10) * Fraction(19, 10) * lower > Fraction(9, 2)
    assert 2 * Fraction(9, 2) ** 2 > 40
    assert 48 * lower**2 > 100
    assert 2 * Fraction(17, 10) * Fraction(19, 10) * lower > 9
    assert 2 * 9**2 > 10 * (10 + 6)
    print(f"Q = {tail}; Q - 29/20 = {tail - lower}")

    tolerance = Fraction(1, 100000)
    loss = 1 - 64 * tolerance
    ratio = 1 / ((1 - 16 * tolerance) * (1 - 8 * tolerance))
    assert (5 / (1 - 8 * tolerance)) ** 2 < 32
    assert 4 * tolerance > Fraction(1, 2**15)
    assert 2 * tolerance < Fraction(1, 384)
    assert Fraction(24000 - 768, 2) - 15 * 768 == 96
    assert 12 * loss**2 * lower**2 > 5 * (5 + 5 * ratio * 16 * tolerance / (1 - 8 * tolerance))
    assert 5 * ratio * (1 + 16 * tolerance) / (Fraction(17, 10) - 8 * tolerance) < 3
    assert loss * Fraction(17, 10) * Fraction(19, 10) * lower > Fraction(9, 2)
    print("Explicit threshold inequalities verified at n = 24000 and tolerance = 1/100000.")

    published = [77, 117, 137, 148, 154, 157, 159, 160, 161]
    sums = {0}
    for value in published:
        shifted = {(s + value) % 616 for s in sums}
        assert sums.isdisjoint(shifted)
        sums |= shifted
    assert len(sums) == 512 and 3 * max(published) < 616
    print("Published example: 512 distinct residues, 104 missing, 3 max(A) = 483 < 616.")

    print("Exact counts of strict counterexamples for t = 0 through 10")
    for n in range(1, 7):
        counts = [counterexample_count(n, t) for t in range(11)]
        print(f"n = {n}: {counts}")


if __name__ == "__main__":
    main()
