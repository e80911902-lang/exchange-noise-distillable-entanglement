"""Check the one-sided window bound and construct a formation ensemble.

The input and output contain only physical qubits. Magnetization gives the
spin yield independently of the crossing counts. No mixed-state optimization
or inference of a general distillation rate is used.
"""
from functools import cache
from itertools import combinations, permutations
from math import comb, log
from pathlib import Path
import json
import platform

import numpy as np


def matchings(sites):
    if not sites:
        yield ()
        return
    for i in range(1, len(sites)):
        for rest in matchings(sites[1:i] + sites[i + 1:]):
            yield ((sites[0], sites[i]),) + rest


def singlet_vector(n, bonds):
    bits = np.indices((2,) * n).reshape(n, -1)
    v = np.ones(2**n)
    for x, y in bonds:
        v *= (bits[y] - bits[x]) / np.sqrt(2)
    return v


@cache
def spin_copies(k):
    """Orthonormal spin-j copies, built from highest weights and lowering."""
    size = 2**k
    raising = np.zeros((size, size))
    for col in range(size):
        for i in range(k):
            if col & (1 << i):
                raising[col ^ (1 << i), col] = 1
    copies = []
    for down in range(k // 2 + 1):
        cols = [index for index in range(size) if index.bit_count() == down]
        _, singular, vh = np.linalg.svd(raising[:, cols], full_matrices=False)
        dimension = k - 2 * down + 1
        for highest in vh[singular < 1e-10]:
            state = np.zeros(size)
            state[cols] = highest
            basis = [state]
            for _ in range(dimension - 1):
                lowered = raising.T @ basis[-1]
                basis.append(lowered / np.linalg.norm(lowered))
            vectors = np.stack(basis, axis=1)
            copies.append(vectors @ vectors.T)
    np.testing.assert_allclose(sum(copies), np.eye(size), atol=1e-12)
    return copies


def project_sites(vector, projector, sites, n):
    order = sites + tuple(i for i in range(n) if i not in sites)
    shape = (2,) * n
    matrix = vector.reshape(shape).transpose(order).reshape(2**len(sites), -1)
    return (projector @ matrix).reshape(shape).transpose(np.argsort(order)).ravel()


@cache
def basis_orders(n, window):
    basis = np.arange(2**n).reshape((2,) * n)
    orders = []
    for perm in permutations(window):
        sites = list(range(n))
        for i, target in zip(window, perm):
            sites[i] = target
        orders.append(basis.transpose(sites).ravel())
    return orders


def twirl(matrix, n, window):
    orders = basis_orders(n, window)
    return sum(matrix[np.ix_(p, p)] for p in orders) / len(orders)


def field_yield(matrix, n, cut):
    # p_j=(2j+1)(q_j-q_{j+1}), with q_m read from the physical density.
    q = np.zeros(cut + 1)
    for left, prob in enumerate(matrix.diagonal().reshape(2**cut, 2**(n-cut)).sum(axis=1)):
        q[left.bit_count()] += prob
    probs = [(cut-2*h+1) * (q[h] - (q[h-1] if h else 0)) for h in range(cut//2+1)]
    assert min(probs) >= -1e-12 and abs(sum(probs)-1) < 1e-12
    return sum(p * log(cut-2*h+1) for h, p in enumerate(probs))


def bell_spin_yield(k):
    return sum((k-2*h+1) * (comb(k, h) - (comb(k, h-1) if h else 0))
               * log(k-2*h+1) for h in range(k//2+1)) / 2**k


def check(n, cut, window, coverings):
    # Use positive, unequal weights and add the physical states without flags.
    weights = np.arange(1, len(coverings)+1, dtype=float)
    weights /= weights.sum()
    rho = np.zeros((2**n, 2**n))
    ensemble_state = np.zeros_like(rho)
    ensemble_entropy = mean_k0 = spin_from_count = 0.0
    pure_residual = entropy_residual = 0.0
    zero_miss = positive_miss = 0
    for weight, bonds in zip(weights, coverings):
        v = singlet_vector(n, bonds)
        pure = np.outer(v, v)
        rho += weight * pure
        crossing = [left for left, right in bonds if left < cut <= right]
        inside = tuple(left for left in crossing if left in window)
        k0 = len(crossing) - len(inside)
        zero_miss += k0 == 0
        positive_miss += k0 > 0
        mean_k0 += weight * k0
        spin_from_count += weight * bell_spin_yield(len(crossing))
        dephased = np.zeros_like(rho)
        ent = 0.0
        for projector in spin_copies(len(inside)):
            projected = project_sites(v, projector, inside, n)
            dephased += np.outer(projected, projected)
            schmidt = np.linalg.svd(projected.reshape(2**cut, -1), compute_uv=False)
            p = schmidt[schmidt > 1e-13]**2
            ent -= p @ np.log(p / p.sum())
        # Each subsequent permutation is local, preserving each pure entropy.
        actual = twirl(pure, n, window)
        explicit = twirl(dephased, n, window)
        pure_residual = max(pure_residual, np.linalg.norm(actual-explicit, ord="fro"))
        entropy_residual = max(entropy_residual, abs(ent-bell_spin_yield(len(inside))-k0*log(2)))
        ensemble_state += weight * explicit
        ensemble_entropy += weight * ent
    sigma = twirl(rho, n, window)
    measured = field_yield(sigma, n, cut)
    lower = field_yield(rho, n, cut)
    errors = {
        "single_cover_state_frobenius": float(pure_residual),
        "unflagged_mixture_state_frobenius": float(np.linalg.norm(sigma-ensemble_state, ord="fro")),
        "component_ensemble_entropy": float(entropy_residual),
        "spin_invariance": abs(measured-lower),
        "spin_vs_crossing_count": abs(measured-spin_from_count),
        "sandwich_violation": max(0., measured-ensemble_entropy, ensemble_entropy-measured-log(2)*mean_k0),
    }
    assert max(errors.values()) < 5e-12, (n, cut, window, errors)
    return {"N": n, "cut": cut, "window": window, "coverings": len(coverings),
            "zero_miss_coverings": zero_miss, "positive_miss_coverings": positive_miss,
            "mean_missed_crossings": mean_k0, "spin_yield": measured,
            "formation_ensemble_entropy": ensemble_entropy, "errors": errors}


def main():
    rows = []
    for n, cuts in [(4, (1, 2, 3)), (6, (2, 3)), (8, (4,))]:
        coverings = list(matchings(tuple(range(n))))
        if n == 8:
            # Include internal dimers, a four-Bell-pair input, and coverings
            # in which only some bonds cross. The window selects any subset.
            coverings = [coverings[0], coverings[22], coverings[40],
                         tuple((i, i+4) for i in range(4))]
        for cut in cuts:
            for width in range(cut+1):
                for window in combinations(range(cut), width):
                    rows.append(check(n, cut, window, coverings))
    errors = {name: max(row["errors"][name] for row in rows) for name in rows[0]["errors"]}
    summary = {"model_sizes": [4, 6, 8], "mixture_window_cases": len(rows),
               "covering_window_cases": sum(row["coverings"] for row in rows),
               "zero_miss_components": sum(row["zero_miss_coverings"] for row in rows),
               "positive_miss_components": sum(row["positive_miss_coverings"] for row in rows),
               "error_maxima": errors}
    out = {"python": platform.python_version(), "numpy": np.__version__, **summary, "rows": rows}
    (Path(__file__).resolve().parents[1] / "results" / "window_checks.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
