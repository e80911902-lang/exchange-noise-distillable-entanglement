"""Unrecorded nearest-neighbor SWAPs. All rates and relative entropies use nats."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from collections import defaultdict
from functools import cache, reduce
from itertools import combinations, product
from math import erfc, exp, log, pi, sqrt
from pathlib import Path
import json

import numpy as np
import scipy
from scipy.sparse.linalg import expm_multiply
from scipy.special import xlogy

RESULTS = Path(__file__).resolve().parents[1] / "results"
from check_mixture_cancellation import generator_and_pure_states
from check_cut_information import entropy, physical_chain
from check_spin_coherence import direct_charge_sectors, kappa
from check_window import field_yield, matchings, spin_copies, twirl

TIMES = [0., .25, 1., 4., 16.]


def shannon(values):
    p = np.maximum(list(values), 0)
    return float(-xlogy(p, p).sum())


def mutual(rho, left, right):
    block = rho.reshape(left, right, left, right)
    return entropy(np.trace(block, axis1=1, axis2=3)) + entropy(
        np.trace(block, axis1=0, axis2=2)) - entropy(rho)


@cache
def representations(size):
    copies = defaultdict(list)
    for proj in spin_copies(size):
        copies[round(np.trace(proj))].append(proj)
    out = []
    for dimension, group in sorted(copies.items()):
        eig, vec = np.linalg.eigh(group[0])
        out.append((dimension, len(group), vec[:, eig > .5], sum(group)))
    return out


def flag_data(groups, projectors):
    flags = []
    for options in product(*(representations(len(sites)) for sites in groups)):
        dims, multiplicities, columns, project = zip(*options)
        basis = reduce(np.kron, columns)
        full = reduce(np.kron, project)
        sectors = [full @ proj for proj in projectors]
        flags.append((dims, int(np.prod(multiplicities)), basis, sectors))
    return flags


def swap(n, i, j):
    order = list(range(n))
    order[i], order[j] = j, i
    indices = np.arange(2**n).reshape((2,)*n).transpose(order).ravel()
    return np.eye(2**n)[indices]


def casimir(n, sites):
    identity = np.eye(2**n)
    return .75 * len(sites) * identity + sum(
        (swap(n, i, j) - .5 * identity for i, j in combinations(sites, 2)),
        np.zeros_like(identity))


def count_terms(cover, cut, deep_a, deep_b):
    crossing = [(i,j) for i,j in cover if i < cut <= j]
    k = len(crossing)
    m = sum(i in deep_a for i,j in crossing)
    n = sum(j in deep_b for i,j in crossing)
    z = sum(i in deep_a and j in deep_b for i,j in crossing)
    kx, ky = [sum((i in group) != (j in group) for i,j in cover)
              for group in (deep_a, deep_b)]
    signal = -3*kappa(k)*(z-m*n/k) if k else 0.
    return signal, (9*kx*ky + 6*z*(z-1))/16


def joint_law(state, flags, spins):
    joint = {}
    for dims, _, _, sectors in flags:
        for j2, proj in zip(spins, sectors):
            weight = np.einsum("ij,ji", proj, state)
            if weight > 1e-14:
                for m2 in range(-j2, j2+1, 2):
                    joint[(dims[:2]+(j2,m2), dims[2:]+(j2,m2))] = weight/(j2+1)
    assert abs(sum(joint.values())-1) < 1e-11
    return joint


def readout_information(law):
    left, right = defaultdict(float), defaultdict(float)
    for (a,b), p in law.items():
        left[a] += p
        right[b] += p
    return shannon(left.values()) + shannon(right.values()) - shannon(law.values())


def physical_checks(n):
    cases = []
    covers = list(matchings(tuple(range(n))))
    _, _, generator, initial = generator_and_pure_states(n)
    probs = [expm_multiply(s*generator,initial) if s else initial for s in TIMES]
    # The independent physical-chain builder uses a recursively enumerated set of covers.
    from half_swap_words import matchings as numbered
    index = {c:i for i,c in enumerate(numbered(list(range(n))))}
    order = [index[c] for c in covers]
    states = list(physical_chain(n, TIMES))
    for cut in sorted({n//2, max(1,n//2-1)}):
        projectors = direct_charge_sectors(n, cut)
        spins = list(range((n-cut)%2, n-cut+1, 2))
        for offset in (1, 2):
            groups = [tuple(range(max(0,cut-offset))), tuple(range(max(0,cut-offset),cut)),
                      tuple(range(cut,min(n,cut+offset))), tuple(range(min(n,cut+offset),n))]
            x, y = groups[0], groups[-1]
            flags = flag_data(groups, projectors)
            terms = np.array([count_terms(c,cut,x,y) for c in covers])
            square = casimir(n, x) @ casimir(n, y)
            dot = sum((.5*swap(n,i,j)-.25*np.eye(2**n) for i in x for j in y),
                      np.zeros_like(square))
            for s, rho, weights in zip(TIMES, states, probs):
                tau = rho
                for group in groups:
                    if len(group)>1:
                        tau = twirl(tau, n, group)
                pinched = sum(p @ tau @ p for p in projectors)
                spin_yield = field_yield(rho, n, cut)
                coherent = entropy(pinched)-entropy(tau)
                hashing = flag_sum = 0.
                for dims, multiplicity, basis, _ in flags:
                    branch = multiplicity * (basis.T @ tau @ basis)
                    trace = np.trace(branch)
                    flag_sum += trace
                    if trace < 1e-14:
                        continue
                    d_a = dims[0]*dims[1]
                    d_b = dims[2]*dims[3]
                    normalized = branch/trace
                    bob = np.trace(normalized.reshape(d_a,d_b,d_a,d_b), axis1=0, axis2=2)
                    hashing += trace*(entropy(bob)-entropy(normalized))
                moment = float(np.einsum('ij,ji',square,rho))
                signal = float(np.einsum('ij,ji',dot,tau-pinched))
                pred = weights[order] @ terms
                lower = signal**2/(2*moment) if moment>1e-12 else 0.
                original, grouped = (joint_law(st, flags, spins) for st in (rho,tau))
                mi_rho, mi_tau = (mutual(st,2**cut,2**(n-cut)) for st in (rho,tau))
                classical = readout_information(original)
                residuals = [abs(flag_sum-1), abs(hashing-spin_yield-coherent),
                             abs(signal-pred[0]), abs(moment-pred[1]),
                             abs(mi_tau-classical-hashing),
                             max(abs(original.get(k,0)-grouped.get(k,0)) for k in original.keys()|grouped.keys()),
                             max(0., lower-coherent, mi_tau-mi_rho, hashing-(mi_rho-classical))]
                assert max(residuals)<1e-9, (n,cut,offset,s,residuals)
                cases.append(dict(N=n,cut=cut,offset=offset,s=s,B_D=spin_yield,group_rate=hashing,
                                  group_gain=coherent,casimir_lower=lower,mutual_information_loss=mi_rho-mi_tau,
                                  unread_upper=mi_rho-classical,max_identity_error=max(residuals)))
    return cases


def relative(a,b):
    values, vectors = np.linalg.eigh((b+b.T)/2)
    q = (vectors.T @ a @ vectors).diagonal()
    keep = values>1e-14
    assert abs(q[~keep].sum())<3e-12
    return float(-entropy(a)-q[keep] @ np.log(values[keep]))


def partner_checks(n):
    from half_swap_words import matchings as numbered
    covers = list(numbered(list(range(n))))
    pure, _, generator, initial = generator_and_pure_states(n)
    laws = [expm_multiply(s*generator, initial) if s else initial for s in TIMES]
    laws.append(np.full(len(covers),1/len(covers)))
    rows = []
    for cut in sorted({n//2, max(1,n//2-1)}):
        groups = defaultdict(list)
        for i,c in enumerate(covers):
            groups[tuple(bond for bond in c if not bond[0]<cut<=bond[1])].append(i)
        refs = [(ids, pure[ids].mean(axis=0)) for ids in groups.values()]
        for s, weights in zip(TIMES+["stationary"], laws):
            rho = np.einsum('c,cij->ij',weights,pure)
            bar = np.zeros_like(rho)
            displayed = 0.
            for ids, uniform in refs:
                pc = weights[ids].sum()
                if pc <= 0:
                    continue
                state = np.einsum('c,cij->ij',weights[ids]/pc,pure[ids])
                bar += pc*uniform
                displayed += pc*(entropy(uniform)-entropy(state))
            hidden = relative(rho,bar)
            assert -2e-11 < hidden < displayed+2e-11
            if s in (0., "stationary"):
                assert abs(hidden)+abs(displayed)<2e-11
            rows.append(dict(N=n,cut=cut,s=s,hidden_partner_cost=hidden,displayed_class_cost=displayed))
    return rows


def heat(h):
    return sqrt(2/pi)*exp(-h*h/8)-h*erfc(h/sqrt(8))/2


if __name__ == "__main__":
    physical = sum((physical_checks(n) for n in (4,6,8)),[])
    partner = sum((partner_checks(n) for n in (4,6,8,10)),[])
    h = 6/5
    delta = heat(h)**2/heat(0)-heat(2*h)
    const = 2*delta**2/(9*heat(0)**2+6*heat(2*h)**2)
    result = dict(numpy=np.__version__,scipy=scipy.__version__,h=h,vector_lower=const,
                  physical=physical,partner=partner)
    (RESULTS / "four_block_checks.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print("Physical and partner checks",len(physical),len(partner),"max identity error",
          max(r["max_identity_error"] for r in physical),"constant",const)
    print([r for r in physical if r["N"]==8 and r["cut"]==4 and r["offset"]==1 and r["s"]==1.])
    print([r for r in partner if r["N"]==10 and r["cut"]==5 and r["s"] in (1.,4.)])
