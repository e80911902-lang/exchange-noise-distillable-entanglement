"""Check all crossing counts by cell tiling and optionally compare Mathar's original PDF."""

import argparse
import re
import subprocess
from collections import Counter
from math import comb, lcm
from pathlib import Path

from check_tilings import DEFAULT_BRICK, exact_covers, junctions, representative


def predicted(m: int, t: int) -> int:
    if m == 0:
        return int(t == 0)
    n = m - 1
    fixed = 0 if n % 2 == 0 and t % 2 else comb(n // 2, t // 2)
    return (comb(n, t) + fixed) // 2


def check_covers(brick: tuple[int, int], max_length: int) -> None:
    strip_height = sum(brick)
    block_length = lcm(*brick)
    for length in range(max_length + 1):
        seen = set()
        observed = Counter()
        total = 0
        for tiling in exact_covers(length, brick):
            total += 1
            key = representative(tiling, length, strip_height)
            if key not in seen:
                seen.add(key)
                observed[junctions(tiling, length, strip_height)] += 1
        m, remainder = divmod(length, block_length)
        assert total == (0 if remainder else 2**m), (brick, length, total)
        expected = Counter() if remainder else Counter({t: predicted(m, t) for t in range(max(1, m))})
        assert observed == expected, (brick, length, observed, expected)
    print(f"{brick[0]} x {brick[1]} bricks: all exact-cover totals and crossing histograms agree for lengths 0..{max_length}.")


def check_source(pdf: Path) -> None:
    page = subprocess.run(
        ["pdftotext", "-f", "37", "-l", "37", "-layout", "-enc", "UTF-8", str(pdf), "-"],
        check=True, capture_output=True, encoding="utf-8",
    ).stdout
    table = page.split("Table 55.", 1)[1].split("Conjecture 30.", 1)[0]
    rows = [list(map(int, line.split())) for line in table.splitlines()
            if re.fullmatch(r"\s*\d+(?:\s+\d+){16}\s*", line)]
    assert [r[0] for r in rows] == list(range(6, 109, 6)), "Unexpected Table 55 layout"
    for length, total, *columns in rows:
        m = length // 6
        assert total == sum(predicted(m, t) for t in range(m)), length
        assert columns == [predicted(m, t) for t in range(15)], length
    print("All 18 row sums and all 270 printed entries in Table 55 agree.")


def check_algebra() -> None:
    import sympy as sp

    x, y = sp.symbols("x y")
    series = 1 + x / 2 * (
        1 / (1 - x * (1 + y)) + (1 + x * (1 + y)) / (1 - x**2 * (1 + y**2))
    )
    original = [
        (1 + 1 / (1 - 2*x)) / 4 + (1 + x) / (2 * (1 - 2*x**2)),
        1 / (1 - x),
        x**2 / ((1 + x) * (1 - x)**2),
        x**3 / ((1 + x) * (1 - x)**3),
        x**4 * (1 + x**2) / ((1 + x)**2 * (1 - x)**4),
        x**5 * (1 + x**2) / ((1 + x)**2 * (1 - x)**5),
    ]
    derived = [series.subs(y, 1)] + [
        sp.diff(series, y, t).subs(y, 0) / sp.factorial(t) for t in range(5)
    ]
    for equation, (left, right) in enumerate(zip(derived, original), start=51):
        assert sp.cancel(left - right) == 0, equation
    print(f"SymPy {sp.__version__}: all six rational identities (51) through (56) hold.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("pdf", nargs="?", type=Path, help="arXiv:1311.6135v1 PDF")
    parser.add_argument("--algebra", action="store_true", help="check the six generating functions with SymPy")
    args = parser.parse_args()
    check_covers(DEFAULT_BRICK, 48)
    for brick in ((2, 5), (3, 4), (4, 6), (3, 7)):
        check_covers(brick, 3 * lcm(*brick))
    if args.pdf is not None:
        check_source(args.pdf)
    if args.algebra:
        check_algebra()
