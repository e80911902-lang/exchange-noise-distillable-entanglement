"""Unrecorded adjacent dimers. Compare singlet-space entropies with physical qubits."""
import json
import os
from pathlib import Path

for key in ('OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'OMP_NUM_THREADS'):
    os.environ[key] = '1'

import numpy as np
import scipy
from scipy import sparse
from scipy.sparse.linalg import LinearOperator, expm_multiply
from scipy.special import xlogy

RESULTS = Path(__file__).resolve().parents[1] / "results"
from schur_dynamics import dyck_paths
from check_window import field_yield, matchings, singlet_vector, twirl


def entropy(matrix):
    values = np.linalg.eigvalsh((matrix + matrix.T) / 2)
    assert min(values) > -1e-9
    values = np.maximum(values, 0)
    return float(-xlogy(values, values).sum())


def swap_blocks(paths):
    index = {p: i for i, p in enumerate(paths)}
    operators = []
    for e in range(len(paths[0]) - 1):
        rows, cols, data = [], [], []
        for i, path in enumerate(paths):
            value = 1.0
            if path[e] != path[e + 1]:
                value = -path[e] / (1 + sum(path[:e]))
                partner = path[:e] + (path[e + 1], path[e]) + path[e + 2:]
                if partner in index:
                    rows.append(index[partner]); cols.append(i); data.append(np.sqrt(1 - value**2))
            rows.append(i); cols.append(i); data.append(value)
        p = sparse.csr_matrix((data, (rows, cols)), shape=(len(paths), len(paths)))
        assert sparse.linalg.norm(p @ p - sparse.eye(len(paths))) < 1e-11
        operators.append(p)
    return operators


def evolve(paths, times):
    d = len(paths)
    swaps = swap_blocks(paths)
    def action(v):
        rho = v.reshape(d, d)
        out = -len(swaps) * rho
        for p in swaps:
            out += (p @ (p @ rho).T).T
        return out.ravel()
    generator = LinearOperator((d*d, d*d), matvec=action, rmatvec=action, dtype=float)
    trace = sum(float(p.diagonal().sum())**2 - d*d for p in swaps)
    initial = paths.index((1, -1) * (len(paths[0]) // 2))
    v = np.zeros(d*d)
    v[initial*d + initial] = 1
    previous = 0
    for s in times:
        if s > previous:
            dt = s - previous
            v = expm_multiply(dt * generator, v, traceA=dt*trace)
        rho = v.reshape(d, d)
        assert abs(rho.trace() - 1) < 1e-10
        yield rho
        previous = s


def cut_residual(rho, paths, cut, total_entropy):
    sectors = {}
    for i, p in enumerate(paths):
        sectors.setdefault(sum(p[:cut]), []).append((p[:cut], p[cut:], i))
    spin_yield = pinched_entropy = within = 0.0
    for height, entries in sectors.items():
        indices = [i for _, _, i in sorted(entries)]
        m = len({left for left, _, _ in entries})
        k = len({right for _, right, _ in entries})
        assert m*k == len(entries)
        block = rho[np.ix_(indices, indices)]
        weight = float(block.trace())
        if weight < 1e-14:
            continue
        e = entropy(block)
        norm = (block/weight).reshape(m, k, m, k)
        left = np.einsum('abcb->ac', norm)
        right = np.einsum('abad->bd', norm)
        within += weight * (entropy(left) + entropy(right) - np.log(weight)) - e
        spin_yield += weight * np.log(1 + height)
        pinched_entropy += e
    coherence = pinched_entropy - total_entropy
    assert min(coherence, within) >= -2e-9
    return dict(B_D=spin_yield, spin_coherence=coherence, multiplicity_information=within,
                full_side_information=coherence + within)


def physical_chain(n, times):
    covers = list(matchings(tuple(range(n))))
    lookup = {c: i for i, c in enumerate(covers)}
    transitions = []
    for e in range(n-1):
        def swap(x):
            return e+1 if x == e else e if x == e+1 else x
        transitions.append([lookup[tuple(sorted(tuple(sorted((swap(x), swap(y)))) for x, y in c))]
                            for c in covers])
    d = len(covers)
    generator = sparse.coo_matrix((np.ones((n-1)*d), (np.ravel(transitions), np.tile(np.arange(d), n-1))),
                                  shape=(d, d)).tocsr() - (n-1)*sparse.eye(d)
    weights = np.zeros(d)
    weights[lookup[tuple((i, i+1) for i in range(0,n,2))]] = 1
    vectors = np.stack([singlet_vector(n, c) for c in covers])
    previous = 0
    for s in times:
        if s > previous:
            weights = expm_multiply((s-previous)*generator, weights)
        yield (vectors.T * weights) @ vectors
        previous = s


def direct_window(rho, n, cut, width, s_ab):
    sites = tuple(range(cut - width, cut))
    averaged = twirl(rho, n, sites)
    def marginal(matrix):
        return np.trace(matrix.reshape(2**cut, 2**(n-cut), 2**cut, 2**(n-cut)), axis1=1, axis2=3)
    raw = entropy(averaged) - s_ab
    local = entropy(marginal(averaged)) - entropy(marginal(rho))
    return dict(width=width, raw=raw, local=local, cross=raw-local)


def main():
    times = [0, .25, 1, 2, 4, 8]
    rows, windows = [], []
    for n in (4, 6, 8, 10, 12, 14):
        paths = [tuple(p) for p in dyck_paths(n)]
        physical = physical_chain(n, times) if n <= 8 else None
        for s, rho in zip(times, evolve(paths, times)):
            total_entropy = entropy(rho)
            physical_rho = next(physical) if physical else None
            if physical_rho is not None:
                assert abs(entropy(physical_rho) - total_entropy) < 1e-9
            for cut in range(1, n):
                result = cut_residual(rho, paths, cut, total_entropy)
                rows.append(dict(N=n, cut=cut, s=s, **result))
                if physical_rho is not None and cut <= n//2:
                    chain = [direct_window(physical_rho, n, cut, w, total_entropy) for w in range(cut+1)]
                    assert min(np.diff([x['cross'] for x in chain]), default=0) > -1e-9
                    assert abs(result['full_side_information'] - chain[-1]['cross']) < 1e-9
                    assert abs(field_yield(physical_rho, n, cut) - result['B_D']) < 1e-9
                    windows.append(dict(N=n, cut=cut, s=s, windows=chain))
        print('verified', n, flush=True)
    peak = max(rows, key=lambda r: r['full_side_information'])
    summary = dict(numpy=np.__version__, scipy=scipy.__version__, rows=rows, physical_windows=windows,
                   largest_observed=peak, scope='prespecified finite grid, not a time or size supremum')
    (RESULTS / 'cut_information.json').write_text(json.dumps(summary, indent=2)+'\n', encoding='utf8')
    print(peak)


if __name__ == '__main__':
    main()
