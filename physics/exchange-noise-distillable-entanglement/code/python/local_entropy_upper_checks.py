"""Check the localized entropy-production inequality and a coset witness."""
from itertools import permutations
from math import exp, log
import json
from pathlib import Path

import numpy as np
from scipy.linalg import eigh, expm
from scipy.special import logsumexp


def swap(order, edge):
    return order[:edge]+(order[edge+1],order[edge])+order[edge+2:]


class FiniteEntropyCheck:
    def __init__(self, length):
        self.length = length
        orders = list(permutations(range(length)))
        order_index = {p:i for i,p in enumerate(orders)}
        self.steps = np.array([[order_index[swap(p,e)] for p in orders] for e in range(length-1)])
        self.size = len(orders)
        self.masks = list(range(1,1<<length))
        self.twirl_data = {}
        self.internal = {}
        self.moves = {}
        for mask in self.masks:
            outside = [i for i in range(length) if not (mask>>i)&1]
            lookup = {}
            coset = []
            for p in orders:
                key = tuple(p[i] for i in outside)
                if key not in lookup:
                    lookup[key] = len(lookup)
                coset.append(lookup[key])
            coset = np.array(coset)
            self.twirl_data[mask] = (coset,np.bincount(coset))
            self.internal[mask] = [e for e in range(length-1) if (mask>>e)&3 == 3]
            self.moves[mask] = [mask^(3<<e) for e in range(length-1) if (mask>>e)&3 in (1,2)]

    def law(self, s):
        lam = (self.length-1)*s
        w = np.zeros(self.size)
        w[0] = 1.
        coefficient = exp(-lam)
        p = coefficient*w
        for k in range(1,121):
            coefficient *= lam/k
            w = w[self.steps].mean(axis=0)
            p += coefficient*w
        assert abs(p.sum()-1)<1e-13 and p.min()>0
        return p

    def twirl(self, vector, mask):
        coset, counts = self.twirl_data[mask]
        return (np.bincount(coset, weights=vector)/counts)[coset]

    def evaluate(self, s, check=False):
        p = self.law(s)
        lp = np.log(p)
        D = (lp[None,:]-lp[self.steps]) @ p
        F = {}
        derivative = {}
        dp = p[self.steps].sum(axis=0)-(self.length-1)*p
        for mask in self.masks:
            q = self.twirl(p,mask)
            lq = np.log(q)
            F[mask] = float(p @ (lp-lq))
            derivative[mask] = float(dp@lp-self.twirl(dp,mask)@lq)
        if not check:
            return F,D
        defects = [derivative[mask] - sum(F[m]-F[mask] for m in self.moves[mask])
                   +sum(D[e] for e in self.internal[mask]) for mask in self.masks]
        assert max(defects) <= 3e-11
        return dict(s=s, maximum_derivative_defect=max(defects),
                    minimum_derivative_defect=min(defects)),D

    def duhamel(self, s):
        initial = 0b011110
        masks = [m for m in self.masks if m.bit_count()==initial.bit_count()]
        index = {m:i for i,m in enumerate(masks)}
        gen = np.zeros((len(masks),len(masks)))
        for m in masks:
            for n in self.moves[m]:
                gen[index[n],index[m]] += 1
                gen[index[m],index[m]] -= 1
        prior, _ = self.evaluate(s/2)
        final, _ = self.evaluate(s)
        row = expm(s*gen/2)[:,index[initial]]
        first = sum(row[i]*prior[m] for i,m in enumerate(masks))
        x, weights = np.polynomial.legendre.leggauss(16)
        source = 0.
        for u,w in zip((x+1)*s/4, weights*s/4):
            row = expm(u*gen)[:,index[initial]]
            _,D = self.evaluate(s-u)
            source += w*sum(row[i]*sum(D[e] for e in self.internal[m]) for i,m in enumerate(masks))
        assert final[initial] <= first-source+3e-11
        return dict(s=s, subset=initial, actual_deficit=final[initial],
                    transported_initial=first, integrated_source=source,
                    upper=first-source)


def relative_entropy(rho, tau):
    vals, vecs = eigh(tau)
    idx = vals>1e-12
    mass = np.diag(vecs.T@rho@vecs)
    assert abs(mass[~idx].sum())<1e-11
    spec = eigh(rho,eigvals_only=True)
    spec = spec[spec>1e-12]
    return float(spec@np.log(spec) - mass[idx]@np.log(vals[idx]))


def multicolor_checks(check, times):
    orders = list(permutations(range(check.length)))
    order_index = {order: index for index, order in enumerate(orders)}
    colorings = sorted(set(permutations((0, 0, 1, 1, 2, 2))))
    color_steps = {colors: [swap(colors, e) for e in range(check.length - 1)]
                   for colors in colorings}
    twirl_steps = {}
    internal_edges = {}
    log_indices = {}
    for colors in colorings:
        first_pair, second_pair = [tuple(i for i, value in enumerate(colors) if value == color)
                                   for color in (1, 2)]
        active_swaps = [(), (first_pair,), (second_pair,), (first_pair, second_pair)]
        orbit = []
        for moves in active_swaps:
            row = []
            for order in orders:
                current = list(order)
                for left, right in moves:
                    current[left], current[right] = current[right], current[left]
                row.append(order_index[tuple(current)])
            orbit.append(row)
        twirl_steps[colors] = np.array(orbit)
        internal_edges[colors] = [e for e, color in enumerate(colors[:-1])
                                  if color and color == colors[e + 1]]
        straddlers = sum(left < 3 <= right for left, right in (first_pair, second_pair))
        log_indices[colors] = straddlers * log(2)

    results = []
    for s in times:
        p = check.law(s)
        lp = np.log(p)
        delta = (lp[None, :] - lp[check.steps]) @ p
        dp = p[check.steps].sum(axis=0) - (check.length - 1) * p
        f = {}
        derivative = {}
        for colors, orbit in twirl_steps.items():
            log_q = np.log(p[orbit].mean(axis=0))
            f[colors] = float(p @ (lp - log_q))
            derivative[colors] = float(dp @ lp - dp[orbit].mean(axis=0) @ log_q)
        maximum_derivative_defect = max(
            derivative[colors] - sum(f[nxt] - f[colors] for nxt in color_steps[colors])
            + sum(delta[edge] for edge in internal_edges[colors])
            for colors in colorings)
        fixed_twirl = check.twirl(check.twirl(p, 0b000111), 0b111000)
        fixed_deficit = float(p @ (lp - np.log(fixed_twirl)))
        maximum_index_defect = max(f[colors] - fixed_deficit - log_indices[colors]
                                   for colors in colorings)
        assert maximum_derivative_defect < 3e-11 and maximum_index_defect < 3e-11
        results.append(dict(s=s, maximum_derivative_defect=maximum_derivative_defect,
                            maximum_index_defect=maximum_index_defect))
    return dict(colorings_checked=len(colorings), results=results)


def score_check():
    length, s, size = 100, 4., 4
    sites = np.arange(length)
    cell = np.arange(48, 48 + size)
    weights = cell - cell.mean()
    scores = np.clip(sites - cell.mean(), -8 * np.sqrt(s), 8 * np.sqrt(s))
    generator = np.eye(length, k=1) + np.eye(length, k=-1)
    generator -= np.diag(generator.sum(axis=1))
    evolved = expm(s * generator) @ scores
    bond_generator = np.eye(length - 1, k=1) + np.eye(length - 1, k=-1) - 2 * np.eye(length - 1)
    evolved_gradient = expm(s * bond_generator) @ np.diff(scores)
    gradient_error = float(np.max(abs(np.diff(evolved) - evolved_gradient)))
    mean = float(weights @ evolved[cell])
    assert gradient_error < 1e-12
    assert mean >= (7 / 8) * weights @ weights

    test_labels = [0, 44, 52, length - 1]
    uniform_statistics = np.array([weights @ np.array(order)
                                   for order in permutations(scores[test_labels])])
    assert abs(uniform_statistics.mean()) < 1e-12
    lam = 0.1 / s
    log_mgf = float(logsumexp(lam * uniform_statistics) - log(len(uniform_statistics)))
    assert log_mgf <= 32 * lam ** 2 * size ** 3 * s
    return dict(length=length, s=s, cell_size=size, mean=mean,
                killed_gradient_error=gradient_error, uniform_log_mgf=log_mgf)


def coset_witness():
    def vector(pairs):
        out = np.zeros(16)
        for a,b in [(0,0),(0,1),(1,0),(1,1)]:
            out[(1<<pairs[0][a])+(1<<pairs[1][b])] = (-1)**(a+b)/2
        return out
    v = vector([(0,2),(1,3)])
    w = vector([(1,2),(0,3)])
    first, second = np.outer(v,v), np.outer(w,w)
    rho = .75*first+.25*second
    tau = (first+second)/2
    bob_swap = np.array([i^12 if ((i>>2)&1)!=((i>>3)&1) else i for i in range(16)])
    singlet = (np.eye(16)-np.eye(16)[bob_swap])/2
    T = tau@(singlet+(np.eye(16)-singlet)/3)
    assert np.max(abs(T-T.T))<1e-12
    pt = T.reshape(4,4,4,4).transpose(2,1,0,3).reshape(16,16)
    norm = float(abs(eigh(pt,eigvals_only=True)).sum())
    before, witness = relative_entropy(rho,tau), relative_entropy(rho,T)
    ideal = .75*log(3)
    class_kl = .75*log(1.5)+.25*log(.5)
    assert abs(norm-1)<1e-12 and abs(witness-before-ideal)<1e-12
    assert before < class_kl
    return dict(partial_transpose_norm=norm, quantum_KL=before,
                classical_KL=class_kl, spin_cost=ideal, witness=witness)


if __name__ == "__main__":
    check = FiniteEntropyCheck(6)
    cases = [check.evaluate(s,check=True) for s in [.3,.8,1.7]]
    decreases = max(float(np.max(b[1]-a[1])) for a,b in zip(cases,cases[1:]))
    assert decreases<=3e-11
    result = dict(L=6, subsets_checked=len(check.masks),
                  differential=[x[0] for x in cases], max_signed_bond_change=decreases,
                  duhamel=check.duhamel(1.7), coset_witness=coset_witness(),
                  multicolor=multicolor_checks(check, [.3, .8, 1.7]), score=score_check(),
                  numpy=np.__version__)
    target = Path(__file__).resolve().parents[1]/"results"/"local_entropy_upper_checks_2026-11-05.json"
    target.write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(result,indent=2))
