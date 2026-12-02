"""Finite physical checks for the quantum entropy upper bound."""

from functools import lru_cache
from itertools import permutations
from math import comb, factorial, log
import json
from pathlib import Path

from singlet_dynamics import flip, total_spin_squared
from half_swap_words import matchings, transformed
from local_entropy_upper_checks import relative_entropy

import numpy as np
import scipy
from scipy.linalg import eigh, expm


def matrix_entropy(matrix, return_log=False):
    spectrum, vectors = eigh(matrix)
    assert spectrum[0] > -1e-10
    positive = spectrum > 1e-13
    logs = np.log(spectrum[positive])
    entropy = -float(spectrum[positive] @ logs)
    if return_log:
        assert positive.all()
        return entropy, (vectors * logs) @ vectors.T
    return entropy


def covering_density(n, covering):
    psi = np.zeros(1 << n)
    for choice in range(1 << len(covering)):
        bits = sum(1 << edge[(choice >> i) & 1] for i, edge in enumerate(covering))
        psi[bits] = (-1) ** choice.bit_count() * 2 ** (-len(covering) / 2)
    return np.outer(psi, psi)


def subset_order(n, sites):
    selected = tuple(sorted(sites, reverse=True))
    remainder = tuple(i for i in reversed(range(n)) if i not in sites)
    return tuple(n - 1 - site for site in selected + remainder)


def marginal(matrix, n, sites):
    axes = subset_order(n, sites)
    d, rest = 1 << len(sites), 1 << (n - len(sites))
    reordered = matrix.reshape((2,) * (2 * n)).transpose(axes + tuple(i + n for i in axes))
    return np.trace(reordered.reshape(d, rest, d, rest), axis1=1, axis2=3)


@lru_cache(maxsize=None)
def spin_blocks(n):
    values, vectors = eigh(total_spin_squared(n, list(range(1 << n))))
    blocks = []
    for r in range(n // 2 + 1):
        j = n / 2 - r
        d = n - 2 * r + 1
        m = comb(n, r) - (comb(n, r - 1) if r else 0)
        subspace = vectors[:, np.isclose(values, j * (j + 1), atol=1e-9, rtol=0)]
        assert subspace.shape[1] == d * m
        blocks.append((d, m, subspace @ subspace.T))
    return blocks


class PhysicalChain:
    def __init__(self, n):
        self.n = n
        basis = [x for x in range(1 << n) if x.bit_count() == n // 2]
        evals, vecs = eigh(total_spin_squared(n, basis))
        self.basis = np.array(basis)
        self.singlets = vecs[:, abs(evals) < 1e-9]
        self.d = self.singlets.shape[1]
        self.initial = tuple((i, i + 1) for i in range(0, n, 2))
        self.rho0 = self.compress(covering_density(n, self.initial))
        self.swaps = []
        index = {x: i for i, x in enumerate(basis)}
        for e in range(n - 1):
            lookup = [index[flip(x, e, e + 1)] for x in basis]
            unitary = self.singlets.T @ self.singlets[lookup]
            self.swaps.append(unitary)
        self.generator = sum(np.kron(u, u) for u in self.swaps) - (n - 1) * np.eye(self.d**2)
        self.twirl = {}
        bit_table = (self.basis[:, None] >> np.arange(n)) & 1
        for mask in range(1 << n):
            sites = [i for i in range(n) if mask & (1 << i)]
            channel = np.zeros_like(self.generator)
            for targets in permutations(sites):
                images = np.arange(n)
                images[sites] = targets
                lookup = [index[x] for x in bit_table @ (1 << images)]
                unitary = self.singlets.T @ self.singlets[lookup]
                channel += np.kron(unitary, unitary)
            self.twirl[mask] = channel / factorial(len(sites))

    def compress(self, matrix):
        return self.singlets.T @ matrix[np.ix_(self.basis, self.basis)] @ self.singlets

    def embed(self, matrix):
        full = np.zeros((1 << self.n, 1 << self.n))
        full[np.ix_(self.basis, self.basis)] = self.singlets @ matrix @ self.singlets.T
        return full

    def state(self, s):
        return (expm(s * self.generator) @ self.rho0.ravel()).reshape(self.d, self.d)

    def average(self, mask, matrix):
        return (self.twirl[mask] @ matrix.ravel()).reshape(self.d, self.d)

    def deficits(self, s, derivatives=False):
        rho = self.state(s)
        entropy, log_rho = matrix_entropy(rho, True)
        delta = np.array([np.sum((rho - u @ rho @ u.T) * log_rho) for u in self.swaps])
        f, slope = {}, {}
        velocity = (self.generator @ rho.ravel()).reshape(self.d, self.d)
        for mask in self.twirl:
            e, log_twirl = matrix_entropy(self.average(mask, rho), True)
            f[mask] = e - entropy
            if derivatives:
                slope[mask] = np.sum(velocity * log_rho - self.average(mask, velocity) * log_twirl)
        return f, delta, slope


def moving_checks(chain):
    def moved(mask, edge):
        return flip(mask, edge, edge + 1)

    rows = []
    for s in (0.19, 0.73, 1.6):
        f, delta, slope = chain.deficits(s, True)
        defects = [slope[m] - sum(f[moved(m, e)] - f[m] for e in range(chain.n - 1))
                   + sum(delta[e] for e in range(chain.n - 1) if (m >> e) & 3 == 3) for m in f]
        assert max(defects) < 2e-10
        rows.append(dict(s=s, subsets=len(f), maximum_derivative_defect=max(defects)))

    start, s, v = 0b011110, 1.6, 1.6 / 3
    masks = [m for m in chain.twirl if m.bit_count() == start.bit_count()]
    index = {m: i for i, m in enumerate(masks)}
    rates = np.zeros((len(masks), len(masks)))
    active = np.array([[(m >> e) & 3 == 3 for e in range(chain.n - 1)] for m in masks])
    for m in masks:
        for e in range(chain.n - 1):
            rates[index[m], index[moved(m, e)]] += 1
            rates[index[m], index[m]] -= 1
    f_at_v, _, _ = chain.deficits(v)
    f_at_s, _, _ = chain.deficits(s)
    transported = expm((s - v) * rates)[index[start]] @ [f_at_v[m] for m in masks]
    integrals = []
    for degree in (12, 24):
        points, weights = np.polynomial.legendre.leggauss(degree)
        source = 0.0
        for u, w in zip((points + 1) * (s - v) / 2, weights * (s - v) / 2):
            _, delta, _ = chain.deficits(s - u)
            source += w * (expm(u * rates)[index[start]] @ active @ delta)
        integrals.append(float(source))
    slack = float(transported - integrals[-1] - f_at_s[start])
    assert slack > -1e-10 and abs(integrals[0] - integrals[1]) < 1e-10
    return dict(differential=rows, duhamel_slack=slack, quadrature_difference=abs(integrals[0] - integrals[1]))


def intersection_checks(chain):
    minima = [float("inf")] * 3
    tested = 0
    for s in (0.19, 0.73, 1.6):
        rho = chain.state(s)
        for grid in ((0b000111, 0b111000), (0b000011, 0b001100, 0b110000)):
            fixed = rho
            for q in grid:
                fixed = chain.average(q, fixed)
            for mask in chain.twirl:
                small = rho
                lower = 0.0
                budget = 0.0
                for q in grid:
                    intersection = q & mask
                    if not intersection:
                        continue
                    small = chain.average(intersection, small)
                    sites = [i for i in range(chain.n) if intersection & (1 << i)]
                    reduced = marginal(chain.embed(rho), chain.n, sites)
                    lower += sum(np.sum(projector * reduced) * log(m / d)
                                 for d, m, projector in spin_blocks(len(sites)))
                    budget += 2 * log(len(sites) + 1) + 3
                outside = [i for i in range(chain.n) if not mask & (1 << i)]
                conditional = matrix_entropy(small) - matrix_entropy(marginal(chain.embed(small), chain.n, outside))
                merged = matrix_entropy(chain.average(mask, rho))
                total = mask.bit_count() * log(2)
                gaps = (conditional - lower, budget - (total - lower),
                        matrix_entropy(fixed) + total - conditional - merged)
                minima = [min(previous, value) for previous, value in zip(minima, gaps)]
                tested += 1
    assert min(minima) > -1e-10
    return dict(cases=tested, minimum_conditional_entropy_slack=minima[0],
                minimum_budget_slack=minima[1], minimum_nested_twirl_slack=minima[2])


def rains_checks(chain, cut, window, s):
    n = chain.n
    covers = list(matchings(list(range(n))))
    index = {m: i for i, m in enumerate(covers)}
    generator = -(n - 1) * np.eye(len(covers))
    for i, m in enumerate(covers):
        for e in range(n - 1):
            generator[index[transformed(m, e)], i] += 1
    probabilities = expm(s * generator)[:, index[chain.initial]]
    physical = sum(p * covering_density(n, m) for p, m in zip(probabilities, covers))
    assert np.max(abs(physical - chain.embed(chain.state(s)))) < 2e-12

    witness = np.zeros_like(physical)
    ideal = 0.0
    window_mask = sum(1 << i for i in window)
    for p, m in zip(probabilities, covers):
        paired = [b for a, b in m if a in window and b >= cut]
        far = sum(a < cut <= b for a, b in m) - len(paired)
        local_weight = sum(projector / d for d, _, projector in spin_blocks(len(paired))) / (1 << far)
        axes = subset_order(n, paired)
        weighted = np.kron(local_weight, np.eye(1 << (n - len(paired))))
        inverse = tuple(np.argsort(axes))
        weight = weighted.reshape((2,) * (2 * n)).transpose(inverse + tuple(i + n for i in inverse)).reshape(physical.shape)
        sigma_cover = chain.embed(chain.average(window_mask, chain.compress(covering_density(n, m))))
        scaled = sigma_cover @ weight
        assert np.max(abs(scaled - scaled.T)) < 1e-11
        witness += p * scaled
        ideal += p * (far * log(2) + sum(d * m_j * log(d) / (1 << len(paired))
                                        for d, m_j, _ in spin_blocks(len(paired))))
    sigma = chain.embed(chain.average(window_mask, chain.compress(physical)))
    d_left, d_right = 1 << cut, 1 << (n - cut)
    pt = witness.reshape(d_right, d_left, d_right, d_left).transpose(2, 1, 0, 3).reshape(physical.shape)
    norm = float(abs(eigh(pt, eigvals_only=True)).sum())
    lift_error = abs(relative_entropy(physical, witness) - relative_entropy(physical, sigma)
                     - relative_entropy(sigma, witness))
    slack = ideal - relative_entropy(sigma, witness)
    assert norm <= 1 + 1e-10 and lift_error < 1e-11 and slack > -1e-11
    return dict(s=s, cut=cut, window=list(window), pt_norm=norm, lifting_error=lift_error,
                spin_cost_slack=slack, quantum_entropy_gain=relative_entropy(physical, sigma))


if __name__ == "__main__":
    four = PhysicalChain(4)
    times = (1e-4, 1e-3, 1e-2)
    costs = [float(four.deficits(s)[1][0]) for s in times]
    assert 0 < costs[0] < costs[1] < costs[2]
    six = PhysicalChain(6)
    result = dict(numpy=np.__version__, scipy=scipy.__version__,
                  four_site_nonmonotonicity=dict(times=times, first_bond_costs=costs),
                  six_site_moving=moving_checks(six), six_site_intersections=intersection_checks(six),
                  six_site_rains=[rains_checks(six, 3, (1, 2), 0.19), rains_checks(six, 4, (1, 2, 3), 0.73)])
    path = Path(__file__).resolve().parents[1] / "results" / "quantum_entropy_upper_checks_2026-11-05.json"
    path.write_text(json.dumps(result, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(result, indent=2))
