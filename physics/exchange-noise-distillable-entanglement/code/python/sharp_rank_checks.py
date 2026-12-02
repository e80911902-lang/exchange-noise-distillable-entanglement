"""Check the finite rank, contact, and conditional-entropy identities."""

from collections import Counter, defaultdict
from itertools import combinations, permutations, product
import json
from math import comb, factorial, prod
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.linalg import eigh
from scipy.sparse.linalg import expm_multiply

from pairing_moment_checks import pairing_kernel
from ppt_L12_uniform_certificate import matchings, transformed


def kl(p, q):
    supported = p > 0
    assert np.all(q[supported] > 0)
    return float(p[supported] @ np.log(p[supported] / q[supported]))


def weighted_rank_check(size):
    lookup, kernel, orders = pairing_kernel(size)
    transitions = []
    for edge in range(size - 1):
        swapped = orders.copy()
        swapped[:, [edge, edge + 1]] = swapped[:, [edge + 1, edge]]
        transitions.append([lookup[tuple(row)] for row in swapped])
    n = len(orders)
    initial = np.zeros(n)
    initial[0] = 1
    results = []
    for beta in (0.0, 1.0, 2.0):
        edges = np.arange(1, size)
        rates = (np.minimum(edges, size - edges) / size) ** beta
        generator = sparse.coo_matrix(
            (np.repeat(rates, n), (np.ravel(transitions), np.tile(np.arange(n), size - 1))),
            shape=(n, n),
        ).tocsr() - rates.sum() * sparse.eye(n)
        u = size ** 2 / 8
        distribution = expm_multiply(u * generator, initial)
        doubled = expm_multiply(2 * u * generator, initial)
        moment = float(distribution @ kernel @ distribution)
        semigroup_error = abs(moment - float(doubled @ kernel[0]))
        assert semigroup_error < 2e-10
        row = dict(beta=beta, u=u, moment=moment, semigroup_error=semigroup_error)
        if size == 4:
            dimension = 1 << size
            powers = 1 << np.arange(size)
            bits = (np.arange(dimension)[:, None] & powers) > 0
            vectors = np.zeros((n, dimension ** 2))
            for index, order in enumerate(orders):
                vectors[index, dimension * np.arange(dimension) + bits @ powers[order]] = dimension ** -0.5
            values, basis = eigh(vectors.T @ vectors / n)
            support = values > 1e-12
            whitened = vectors @ basis[:, support] / values[support] ** 0.25
            sandwiched = whitened.T @ (distribution[:, None] * whitened)
            row["direct_choi_error"] = abs(moment - float(np.sum(sandwiched ** 2)))
            assert row["direct_choi_error"] < 2e-10
        results.append(row)
    return dict(size=size, cases=results)


def cycle_types(size, lower=1):
    if size == 0:
        yield ()
    for first in range(lower, size + 1):
        for tail in cycle_types(size - first, first):
            yield (first,) + tail


def critical_coefficient_check(size):
    spin_deficits = range(size // 2 + 1)
    tested = [(b, d) for b in spin_deficits for d in range(1, size // 2 + 1)
              if size - 2 * b >= d and b >= d]
    numerators = dict.fromkeys(tested, 0)
    for cycles in cycle_types(size):
        fixed = [1] + [0] * (size // 2)
        for length in cycles:
            for count in range(size // 2, length - 1, -1):
                fixed[count] += fixed[count - length]
        characters = [fixed[0]] + [y - x for x, y in zip(fixed, fixed[1:])]
        centralizer = prod(length ** n * factorial(n) for length, n in Counter(cycles).items())
        class_size = factorial(size) // centralizer
        for b, d in tested:
            numerators[b, d] += class_size * characters[b] ** 2 * characters[d]
    assert all(numerators[b, d] == factorial(size) * (d // 2 + 1) for b, d in tested)
    return dict(size=size, exact_coefficients=len(tested))


def critical_trial_check():
    size = 64
    shells = []
    for start in (4, 8, 16):
        x = np.arange(1, start)
        vector = np.sin(2 * np.pi * x / start)
        vector /= np.linalg.norm(vector)
        shells.append(list(zip(start + x, vector)))
    weights = (np.minimum(np.arange(1, size), np.arange(size - 1, 0, -1)) / size) ** 2
    results = []
    for d in range(1, len(shells) + 1):
        states = []
        for selection in combinations(shells, d):
            v = {sum(1 << (int(x) - 1) for x, _ in entry): prod(a for _, a in entry)
                 for entry in product(*selection)}
            states.append(v)
        compressed = np.zeros((len(states), len(states)))
        max_raising = 0.0
        for j, v in enumerate(states):
            action = defaultdict(float)
            raising = defaultdict(float)
            for mask, amplitude in v.items():
                for site in range(size):
                    if mask & (1 << site):
                        raising[mask ^ (1 << site)] += amplitude
                for edge, rate in enumerate(weights):
                    if (mask >> edge) & 3 in (1, 2):
                        action[mask] += rate * amplitude
                        action[mask ^ (3 << edge)] -= rate * amplitude
            max_raising = max(max_raising, max(abs(x) for x in raising.values()))
            for i, other in enumerate(states):
                compressed[i, j] = sum(a * action[mask] for mask, a in other.items())
        offdiagonal = compressed - np.diag(np.diag(compressed))
        assert max_raising < 1e-13 and np.max(abs(offdiagonal)) < 1e-13
        assert np.max(np.diag(compressed)) * size ** 2 <= 16 * np.pi ** 2 * d
        results.append(dict(defects=d, trial_states=len(states), max_raising_residual=max_raising,
                            max_offdiagonal=float(np.max(abs(offdiagonal))),
                            maximum_scaled_energy=float(np.max(np.diag(compressed)) * size ** 2)))
    return dict(size=size, cases=results)


def exclusion_generator(half):
    sites = range(1 - half, half + 1)
    states = list(combinations(sites, half))
    index = {state: i for i, state in enumerate(states)}
    gen = np.zeros((len(states), len(states)))
    for i, state in enumerate(states):
        occupied = set(state)
        for site in state:
            for nbr in (site - 1, site + 1):
                if nbr in sites and nbr not in occupied:
                    new_state = tuple(sorted((occupied - {site}) | {nbr}))
                    gen[i, index[new_state]] += 1
                    gen[i, i] -= 1
    return np.asarray(states)[:, ::-1], gen


def contact_check(half):
    positions, gen = exclusion_generator(half)
    sums = np.cumsum(positions, axis=1)
    gaps = np.column_stack((half - positions[:, 0], -np.diff(positions, axis=1) - 1,
                            positions[:, -1] - (1 - half)))
    adjacent = (gaps == 0).astype(float)
    drift = adjacent[:, 1:] - adjacent[:, [0]]
    assert np.array_equal(gen @ sums, drift)
    eigen, vectors = eigh(gen)
    results = []
    for s in (0.25, 1.0, 3.0):
        probability = (vectors[0] * np.exp(s * eigen)) @ vectors.T
        integral = np.full_like(eigen, s)
        nonzero = abs(eigen) > 1e-12
        integral[nonzero] = np.expm1(s * eigen[nonzero]) / eigen[nonzero]
        occupation = ((vectors[0] * integral) @ vectors.T) @ adjacent
        error = np.max(abs(occupation[1:] - occupation[0] - (probability @ sums - sums[0])))
        assert error < 2e-11
        results.append(dict(s=s, maximum_error=float(error), mean_tip_contact=float(occupation[1])))
    return dict(length=2 * half, occupancy_states=len(positions), cases=results)


def residence_check(half):
    positions, gen = exclusion_generator(half)
    results = []
    for i in range(1, half - 1):
        right_distance = positions[:, i - 1] - positions[:, i]
        left_distance = positions[:, i] - positions[:, i + 1]
        killing = 2 * ((right_distance == 1).astype(int) + (left_distance == 1))
        killed = gen - np.diag(killing)
        product_bound = right_distance * left_distance / 2
        drift = killed @ product_bound
        assert np.max(drift) <= -1
        exact_mean = np.linalg.solve(-killed, np.ones(len(positions)))
        assert np.max(exact_mean - product_bound) < 1e-12
        results.append(dict(rank_from_right=i + 1, max_bound_drift=float(np.max(drift)),
                            packed_mean=float(exact_mean[0]),
                            max_mean_minus_bound=float(np.max(exact_mean - product_bound))))
    return dict(length=2 * half, occupancy_states=len(positions), internal_ranks=results)


def pairing_table_check():
    length, half = 8, 4
    coverings = list(matchings(list(range(length))))
    index = {m: i for i, m in enumerate(coverings)}
    source = np.arange(len(coverings))
    neighbors = np.array([[index[transformed(m, edge)] for m in coverings]
                          for edge in range(length - 1)])
    gen = sparse.coo_matrix(
        (np.ones(neighbors.size), (neighbors.ravel(), np.tile(source, length - 1))),
        shape=(len(source), len(source)),
    ).tocsr() - (length - 1) * sparse.eye(len(source))
    initial = np.zeros(len(source))
    initial[index[tuple((i, i + 1) for i in range(0, length, 2))]] = 1
    probabilities = expm_multiply(0.8 * gen, initial)

    cell = (1, 2, 3)
    reference = np.zeros(len(source))
    for permuted in permutations(cell):
        relabel = dict(zip(cell, permuted))
        for m, mass in zip(coverings, probabilities):
            moved = tuple(sorted(tuple(sorted((relabel.get(a, a), relabel.get(b, b))))
                                 for a, b in m))
            reference[index[moved]] += mass / factorial(len(cell))
    classes, orbits = defaultdict(list), defaultdict(list)
    crossings = []
    for i, m in enumerate(coverings):
        inside = tuple((a, b) for a, b in m if (a < half) == (b < half))
        cross = tuple((a, b) for a, b in m if a < half <= b)
        crossings.append(cross)
        fixed = tuple((a, b) for a, b in cross if a not in cell)
        images = tuple(sorted(b for a, b in cross if a in cell))
        classes[inside].append(i)
        orbits[inside, fixed, images].append(i)

    comparison = np.zeros(len(source))
    class_kl, row_kl, frobenius = 0., 0., 0.
    ideal = 0.
    for inds in classes.values():
        p, q = probabilities[inds], reference[inds]
        mass = p.sum()
        class_kl += mass * kl(p / mass, q / q.sum())
        table = np.zeros((half, half))
        for i in inds:
            for a, b in crossings[i]:
                table[a, b - half] += probabilities[i] / mass
        frobenius += mass * np.sum(table ** 2)
    for (_, fixed, images), inds in orbits.items():
        p = probabilities[inds]
        mass = p.sum()
        comparison[inds] = mass / len(inds)
        k = len(images)
        ideal += mass * (len(fixed) + (k > 0))
        if k > 0:
            table = defaultdict(lambda: np.zeros(k))
            for i in inds:
                for a, b in crossings[i]:
                    if a in cell:
                        table[a][images.index(b)] += probabilities[i] / mass
            row_kl += mass * sum(kl(row, np.full(k, 1 / k)) for row in table.values())
    orbit_kl = kl(probabilities, comparison)
    full_kl = kl(probabilities, reference)
    assert orbit_kl <= class_kl + 1e-12 and class_kl <= full_kl + 1e-12
    assert row_kl <= 2 * orbit_kl + 1e-12 and frobenius <= ideal + 4 * orbit_kl + 1e-12
    return dict(length=length, s=0.8, classes=len(classes), orbits=len(orbits),
                average_squared_norm=frobenius, ideal=ideal, cell_orbit_kl=orbit_kl,
                conditional_reference_kl=class_kl, full_covering_kl=full_kl, row_kl=row_kl)


if __name__ == "__main__":
    result = dict(
        weighted_ranks=[weighted_rank_check(k) for k in (4, 6)],
        critical_coefficients=[critical_coefficient_check(k) for k in (8, 12, 16)],
        critical_trial=critical_trial_check(),
        contact=[contact_check(half) for half in (3, 4, 5)],
        replica_residence=[residence_check(half) for half in (3, 4, 5)],
        conditional_table=pairing_table_check(),
        numpy=np.__version__,
    )
    target = Path(__file__).resolve().parents[1] / "results" / "sharp_rank_checks_2026-11-05.json"
    target.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
