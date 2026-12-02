"""Check the fixed-endpoint Rains moment on exact finite model geometries."""
from collections import defaultdict
from itertools import permutations
from math import comb
import json
from pathlib import Path

import numpy as np
from scipy import sparse
from scipy.linalg import eigh
from scipy.sparse.linalg import expm_multiply

from ppt_L12_uniform_certificate import matchings, transformed


def pairing_characters(k):
    perms = np.array(list(permutations(range(k))), dtype=int)
    if k == 0:
        return {(): 0}, np.ones((1,1), dtype=int), np.zeros((1,1), dtype=int), perms
    lookup = {tuple(p): i for i, p in enumerate(perms)}
    subset_powers = 1 << np.arange(k)
    fixed = np.zeros((len(perms), k // 2 + 1), dtype=int)
    masks = np.arange(1 << k)
    sizes = np.array([int(i).bit_count() for i in masks])
    for i, p in enumerate(perms):
        permuted = ((masks[:, None] & subset_powers) > 0) @ subset_powers[p]
        fixed[i] = np.bincount(sizes[permuted == masks], minlength=k + 1)[: k // 2 + 1]
    characters = np.diff(fixed, axis=1, prepend=0)
    relative = np.argsort(perms, axis=1)[:, perms]
    indices = np.array([lookup[tuple(p)] for p in relative.reshape(-1, k)])
    return lookup, characters, indices.reshape(len(perms), len(perms)), perms


def pairing_kernel(k):
    lookup, characters, relative, perms = pairing_characters(k)
    dimensions = characters[0]
    q = (k + 1 - 2 * np.arange(k // 2 + 1)) * dimensions / (1 << k)
    xi = characters @ np.sqrt(q)
    kernel = xi[relative] ** 2
    assert np.allclose(kernel.sum(axis=1), len(perms), rtol=0, atol=2e-11)
    assert np.allclose(kernel, kernel.T, rtol=0, atol=1e-12)
    assert kernel[0, 0] <= sum(int(m)**2 for m in dimensions) + 1e-12
    return lookup, kernel, perms


def direct_reference_check(k, kernel, perms):
    d = 1 << k
    powers = 1 << np.arange(k)
    bits = (np.arange(d)[:, None] & powers) > 0
    states = np.zeros((len(perms), d * d))
    for i, p in enumerate(perms):
        states[i, d * np.arange(d) + bits @ powers[p]] = 1 / np.sqrt(d)
    uniform = states.T @ states / len(perms)
    eig, vec = eigh(uniform)
    idx = eig > 1e-12
    assert idx.sum() == comb(2*k, k) // (k+1)
    whitened = (states @ vec[:, idx]) / eig[idx] ** 0.25
    weights = np.arange(1., len(perms)+1)
    weights /= weights.sum()
    sandwiched = whitened.T @ (weights[:, None] * whitened)
    error = abs(float(weights @ kernel @ weights) - float(np.sum(sandwiched**2)))
    assert error < 1e-12
    return error


def chain_data(L, lookups):
    n = L // 2
    ms = list(matchings(list(range(L))))
    ix = {m: i for i, m in enumerate(ms)}
    p0 = np.zeros(len(ms))
    p0[ix[tuple((i, i+1) for i in range(0, L, 2))]] = 1
    cols = np.array([[ix[transformed(m, b)] for m in ms] for b in range(L-1)])
    classes = defaultdict(list)
    for i, matching in enumerate(ms):
        internal = tuple((a,b) for a,b in matching if (a<n) == (b<n))
        left_to_right = [b for a,b in matching if a<n<=b]
        order = {r: j for j,r in enumerate(sorted(left_to_right))}
        perm = tuple(order[r] for r in left_to_right)
        classes[internal].append((i, perm))
    packed = defaultdict(list)
    for group in classes.values():
        inds, perms = zip(*group)
        k = len(perms[0])
        lookup = lookups[k]
        order = np.argsort([lookup[p] for p in perms])
        assert len(group) == len(lookup)
        packed[k].append(np.array(inds)[order])
    return p0, cols, {k: np.stack(inds) for k, inds in packed.items()}


def chain(L, kernels):
    p0, cols, packed = chain_data(L, {k: spec[0] for k, spec in kernels.items()})
    shape = (len(p0), len(p0))
    gen = sparse.coo_matrix(
        (np.ones(cols.size), (np.tile(np.arange(len(p0)), L-1), cols.ravel())),
        shape=shape,
    ).tocsr() - (L-1) * sparse.eye(len(p0))
    rows = []
    last = 0
    for t in [.2, .5, 1., 2., 4., 8.]:
        p0 = expm_multiply((t-last)*gen, p0)
        assert abs(p0.sum()-1) < 1e-11 and np.min(p0) >= 0
        cost = 0.
        for k, groups in packed.items():
            kernel = kernels[k][1]
            for inds in groups:
                w = p0[inds]
                mass = w.sum()
                if mass > 0:
                    nu = w / mass
                    cost += mass * np.log(max(1., nu @ kernel @ nu))
        rows.append(dict(L=L,t=t,average_log_pairing_moment=float(cost)))
        last = t
    return rows


if __name__ == "__main__":
    kernels = {k: pairing_kernel(k) for k in [0,2,4,6]}
    direct = {k: direct_reference_check(k, kernels[k][1], kernels[k][2]) for k in [2,4]}
    uniform_on_even = np.array([
        sum(p[i]>p[j] for i in range(6) for j in range(i+1,6)) % 2 == 0
        for p in kernels[6][2]
    ], dtype=float)
    uniform_on_even /= uniform_on_even.sum()
    even_moment = float(uniform_on_even @ kernels[6][1] @ uniform_on_even)
    assert abs(even_moment-1) < 1e-12
    cases = chain(8, kernels) + chain(12, kernels)
    out = dict(scope="Floating-point checks only; no size or time extrapolation.",
               direct_errors=direct,even_permutations_K6_moment=even_moment,
               homogeneous_chain=cases,numpy=np.__version__)
    target = Path(__file__).resolve().parents[1] / "results" / "pairing_moment_checks_2026-11-05.json"
    target.write_text(json.dumps(out, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(out, indent=2))
