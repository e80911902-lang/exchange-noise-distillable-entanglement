"""Check the spanning-tree purity bound and the true two-particle kernel."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import comb, exp, factorial, prod
import json
from pathlib import Path

from quantum_entropy_upper_checks import PhysicalChain, covering_density
from half_swap_words import matchings, transformed

import numpy as np
from scipy import sparse
from scipy.linalg import expm
from scipy.sparse.linalg import expm_multiply


def sphere_dimension(n):
    return comb(n + 3, 3)


def normalized_purity_integral(covering, cells):
    """Integrate the complex-sphere monomials by exact factorial moments."""
    index = {site: i for i, cell in enumerate(cells) for site in cell}
    edges = [(index[a], index[b]) for a, b in covering if a in index and b in index]
    multiplicities = Counter()
    for colors in product(range(4), repeat=len(edges)):
        profile = [0] * (4 * len(cells))
        for (i, j), color in zip(edges, colors):
            profile[4 * i + color] += 1
            profile[4 * j + color] += 1
        multiplicities[tuple(profile)] += 1
    integral = Fraction(0)
    for profile, count in multiplicities.items():
        weight = Fraction(count**2)
        for i in range(len(cells)):
            powers = profile[4 * i:4 * i + 4]
            weight *= Fraction(6 * prod(factorial(p) for p in powers), factorial(3 + sum(powers)))
        integral += weight
    return integral * prod(sphere_dimension(len(cell)) for cell in cells)


def normalized_purity_loops(covering, cells):
    window = set().union(*cells)
    active = [(a, b) for a, b in covering if a in window or b in window]
    partner = {a: b for x, y in active for a, b in ((x, y), (y, x))}
    total = 0
    for images in product(*(permutations(cell) for cell in cells)):
        mapping = {site: site for site in partner}
        for cell, image in zip(cells, images):
            mapping.update(zip(cell, image))
        other = {mapping[a]: mapping[b] for a, b in partner.items()}
        unseen = set(partner)
        loops = 0
        while unseen:
            loops += 1
            pending = [next(iter(unseen))]
            while pending:
                site = pending.pop()
                if site in unseen:
                    unseen.remove(site)
                    pending.extend((partner[site], other[site]))
        total += 4**loops
    return Fraction(total, prod(factorial(len(cell)) for cell in cells))


def purity_checks():
    cases = (
        ("parallel", 4, ((0, 2), (1, 3)), ((0, 1), (2, 3)), 2),
        ("loop_and_partners", 8, ((0, 1), (2, 3), (4, 6), (5, 7)), ((0, 1, 2), (3, 4, 5)), 1),
        ("two_trees_and_partner", 10, ((0, 3), (1, 7), (2, 9), (4, 6), (5, 8)),
         ((0, 1, 2), (3, 4, 5), (6, 7, 8)), 2),
        ("disconnected", 8, ((0, 1), (2, 3), (4, 5), (6, 7)), ((0, 1, 2, 3), (4, 5, 6, 7)), 0),
    )
    four = PhysicalChain(4)
    rows = []
    for name, n, covering, cells, trees in cases:
        integral = normalized_purity_integral(covering, cells)
        loops = normalized_purity_loops(covering, cells)
        assert integral == loops
        row = dict(case=name, sites=n, trees=trees, exact_normalized_purity=str(integral))
        if trees:
            bound = Fraction(prod(sphere_dimension(len(cell)) for cell in cells),
                             sphere_dimension(trees) ** (len(cells) - 1))
            assert integral <= bound
            row["tree_upper"] = str(bound)
        if n == 4:
            state = four.compress(covering_density(n, covering))
            for cell in cells:
                state = four.average(sum(1 << site for site in cell), state)
            error = abs(float(integral) - (1 << n) * np.sum(state**2))
            assert error < 1e-11
            row["physical_matrix_error"] = float(error)
        rows.append(row)
    return rows


def pair_generator(n):
    pairs = list(combinations(range(n), 2))
    index = {pair: i for i, pair in enumerate(pairs)}
    sources, targets = [], []
    for source, (x, y) in enumerate(pairs):
        for hop in ((x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)):
            target = index.get(hop)
            if target is not None:
                sources.append(source)
                targets.append(target)
    degree = np.bincount(np.asarray(sources, dtype=int), minlength=len(pairs))
    generator = sparse.csr_matrix((np.ones(len(targets)), (targets, sources)),
                                  shape=(len(pairs), len(pairs)))
    return pairs, generator - sparse.diags(degree, dtype=float, format="csr")


def pair_checks():
    rows = []
    for n in (4, 8, 16, 32):
        pairs, generator = pair_generator(n)
        gaps = np.array([b - a - 1 for a, b in pairs])
        target = np.array([b == a + 1 and a % 2 == 0 for a, b in pairs], dtype=float)
        diag = -2 * np.r_[1, 2 * np.ones(n - 3), 1]
        gap_generator = sparse.diags((2 * np.ones(n - 2), diag, 2 * np.ones(n - 2)), (-1, 0, 1))
        initial_gap = np.eye(n - 1)[0]
        for t in (1.25, 4.0, n**2 / 2):
            adjacent = expm_multiply(t * generator, (gaps == 0).astype(float))
            matched = expm_multiply(t * generator, target)
            reflected = expm_multiply(t * gap_generator, initial_gap)[gaps]
            reflected_before = expm_multiply((t - 1) * gap_generator, initial_gap)[gaps]
            assert np.min(adjacent - reflected) > -1e-11
            assert np.min(matched - exp(-4) * reflected_before / 2) > -1e-11
            rows.append(dict(sites=n, time=t, pairs=len(pairs),
                             smallest_adjacent_gap_slack=float(min(adjacent - reflected)),
                             smallest_correct_parity_slack=float(min(matched - exp(-4) * reflected_before / 2))))
    return rows


def true_cover_checks():
    n = 8
    covers = list(matchings(list(range(n))))
    index = {m: i for i, m in enumerate(covers)}
    generator = -(n - 1) * np.eye(len(covers))
    for i, matching in enumerate(covers):
        for edge in range(n - 1):
            generator[index[transformed(matching, edge)], i] += 1
    pairs, exclusion = pair_generator(n)
    dimer = tuple((x, x + 1) for x in range(0, n, 2))
    membership = np.array([[pair in m for pair in pairs] for m in covers])
    rows = []
    for t in (0.23, 1.11, 3.5):
        probability = expm(t * generator)[:, index[dimer]]
        pair_law = expm_multiply(t * exclusion, np.array([pair in dimer for pair in pairs], dtype=float))
        discrepancy = float(max(abs(probability @ membership - pair_law)))
        assert discrepancy < 2e-12
        rows.append(dict(time=t, maximum_reversal_error=discrepancy))
    cells = (set((0, 1)), set((2, 3)), set((4, 5)), set((6, 7)))
    checked = 0
    for m in covers:
        for a, b in combinations(cells, 2):
            k_ab = sum((x in a and y in b) or (x in b and y in a) for x, y in m)
            counts = [sum((x in sites) != (y in sites) for x, y in m) for sites in (a, b, a | b)]
            assert 2 * k_ab == counts[0] + counts[1] - counts[2]
            checked += 1
    return dict(pair_probabilities=rows, cut_identities_checked=checked)


if __name__ == "__main__":
    result = dict(numpy=np.__version__, purity=purity_checks(),
                  two_particle_exclusion=pair_checks(), covering=true_cover_checks())
    output = Path(__file__).resolve().parents[1] / "results" / "logarithmic_growth_checks_2026-11-05.json"
    output.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
