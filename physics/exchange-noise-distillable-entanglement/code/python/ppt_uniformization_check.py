"""Exact finite L8, j=1 positivity certificate plus Gale and star checks.

No sampled physical time enters the certificate. Schur projection is reused
from the previous independent physical basis, then checked on exact matrices.
"""
import hashlib
from itertools import combinations
import json
from pathlib import Path
import time
import numpy as np
from bruhat_j1_certificate import classify_j1
from half_swap_words import canonical, transformed

ROOT = Path(__file__).resolve().parents[1]
N = 8
STOP = 600


def positive_leading_pivots(A):
    """Fraction-free symmetric elimination; pivots are leading minors."""
    a = [list(map(int, row)) for row in A]
    prev = 1
    pivots = []
    for k in range(len(a)):
        p = a[k][k]
        pivots.append(p)
        if p <= 0:
            break
        for i in range(k+1, len(a)):
            for j in range(i, len(a)):
                t, rem = divmod(a[i][j]*p - a[i][k]*a[k][j], prev)
                assert rem == 0
                a[i][j] = a[j][i] = t
        prev = p
    return pivots


def stable_perm(U, n):
    """Label-to-site order; permutations are zero based."""
    A, B = iter(range(n)), iter(range(n,2*n))
    U = set(U)
    return tuple(next(A) if i in U else next(B) for i in range(2*n))


def inv(p):
    return sum(x > y for i,x in enumerate(p) for y in p[i+1:])


def bruhat_le(p, q):
    return all(sum(x <= j for x in p[:i]) >= sum(x <= j for x in q[:i])
               for i in range(1,len(p)+1) for j in range(len(p)))


def matching(g):
    return canonical(zip(g[::2],g[1::2]))


def star_checks():
    out = []
    for n in (2,4,6,8):
        d = n*(n-1)//2
        g0 = stable_perm(range(0,2*n,2), n)
        u = (0,1)+tuple(range(2,2*n-2,2))
        base = stable_perm(u,n)
        assert inv(g0) == d and inv(base) == d-2*n+3
        gs = set()
        for a in range(1,n):
            ka = [0,a]+[i for i in range(1,n) if i != a]
            for b in range(n-1):
                kb = [i for i in range(n-1) if i != b]+[b,n-1]
                k = ka+[i+n for i in kb]
                g = tuple(k[x] for x in base)
                assert inv(g) == inv(base)+(a-1)+(n-2-b) <= d-1
                assert bruhat_le(g,g0)
                M = matching(g)
                assert (0,a) in M and (b+n,2*n-1) in M
                assert sum(i<n<=j for i,j in M) == n-2
                gs.add(g)
        assert len(gs) == (n-1)**2
        out.append(dict(n=n, min_all_crossing_length=d, star_count=len(gs),
                        base_length=inv(base), all_star_lengths_and_rank_counts_exact=True))
    return out


def main():
    start = time.perf_counter()
    rows,_ = classify_j1()
    matrices = [rec["integer_pt_factor_3over16"] for rec in rows]
    cats = [rec["K"] for rec in rows]
    all_m = [rec["matching"] for rec in rows]
    lookup = {m:i for i,m in enumerate(all_m)}
    n = len(all_m)
    eye9 = np.eye(9,dtype=np.int64)
    e = stable_perm(range(0,8,2),4)
    mx = np.array(matrices,dtype=np.int64)
    flip = np.array([[int(i//3==j%3 and i%3==j//3) for j in range(9)]
                    for i in range(9)],dtype=np.int64)
    assert np.array_equal(mx[lookup[matching(e)]],flip)
    all_u = list(combinations(range(8),4))
    indices = [lookup[matching(stable_perm(U,4))] for U in all_u]
    w = np.zeros(9,dtype=np.int64); w[2]=1; w[6]=-1
    gale_all = mx[indices].sum(axis=0)
    assert int(w@gale_all@w) == -16 and np.array_equal(flip@w,-w)
    lower_u = [V for V in all_u if all(a<=b for a,b in zip(V,range(0,8,2)))]
    lower = mx[[lookup[matching(stable_perm(U,4))] for U in lower_u]].sum(axis=0)
    # Use a separate witness for the minimal ideal. An eigenvector proposes
    # the integer vector; its exact quadratic form, not the float, certifies it.
    _, vec = np.linalg.eigh(lower.astype(float))
    w_min = np.rint(100*vec[:,0]).astype(np.int64)
    min_exact = int(w_min@lower@w_min)
    assert min_exact < 0
    assert np.array_equal(mx.sum(axis=0),40*eye9)
    assert n == 105 and cats.count(4) == 24

    steps = [[lookup[transformed(m,b)] for m in all_m] for b in range(7)]
    T = 7*np.eye(n,dtype=np.int64)
    for p in steps:
        T[np.arange(n),p] += 1
    assert np.array_equal(T,T.T) and np.all(T.sum(axis=0)==14)
    G = 2079*np.eye(n,dtype=np.int64)-150*T+20
    gap = positive_leading_pivots(G)
    assert len(gap)==n and min(gap)>0
    # PSD on the zero-sum subspace is analytic: P averages 7 orthogonal projectors.
    assert 44*21*991**STOP < 8*1000**STOP
    assert 4*10001**(STOP-1) < 5*9999**(STOP-1)

    v = [0]*n
    v[lookup[tuple((a,a+1) for a in range(0,8,2))]] = 1
    # Sparse integer list for the linear map from counts to matrices.
    sparse_weights = [[(z,int(mx[z,i,j])) for z in range(n) if mx[z,i,j]]
                      for i in range(9) for j in range(i,9)]
    ci4 = [i for i,k in enumerate(cats) if k==4]
    certificates = []
    for k in range(STOP):
        assert sum(v)==14**k
        count4 = sum(v[i] for i in ci4)
        if k < 6:
            assert count4==0
        else:
            assert count4>0
            S = [[0]*9 for _ in range(9)]
            it = iter(sparse_weights)
            for i in range(9):
                for j in range(i,9):
                    S[i][j]=S[j][i]=sum(v[z]*a for z,a in next(it))
            W = [[4*S[i][j]-count4*int(i==j) for j in range(9)] for i in range(9)]
            pivots = positive_leading_pivots(W)
            row = dict(k=k, leading_minor_signs=[int(x>0)-int(x<0) for x in pivots],
                       certificate_sha256=hashlib.sha256(str(pivots).encode()).hexdigest())
            if len(pivots)!=9 or min(pivots)<=0:
                row["margin_failure_exact_numerator"]=W
                row["unadjusted_leading_minor_signs"]=[
                    int(x>0)-int(x<0) for x in positive_leading_pivots(S)]
                certificates.append(row)
                break
            certificates.append(row)
        v = [7*c+sum(v[p[i]] for p in steps) for i,c in enumerate(v)]

    passed = len(certificates)==STOP-6 and all(
        r["leading_minor_signs"]==[1]*9 for r in certificates)
    report = dict(
        scope="L8 j=1. Margins through k=599 plus exact contraction beyond; no time grid.",
        number_matchings=n, spectral_upper_bound="99/100",
        gap_leading_minor_signs=[1]*n,
        gap_minor_sha256=hashlib.sha256(str(gap).encode()).hexdigest(),
        stationary_scaled_matrix="8/21 I", steps_past_cutoff_norm_bound="991/1000",
        cutoff=STOP, all_predeclared_margin_checks_passed=passed, certificates=certificates,
        probability_ratio_and_tail_exact=True,
        full_gale_ideal=dict(size=len(all_u), witness=w.tolist(), expectation=-16, scaled_matrix=gale_all.tolist()),
        minimum_all_crossing_gale_ideal=dict(size=len(lower_u), witness=w_min.tolist(), expectation=min_exact,
                                            scaled_matrix=lower.tolist()),
        general_star_checks=star_checks(), seconds=time.perf_counter()-start)
    (ROOT/"results"/"ppt_uniformization_exact_2026-11-05.json").write_text(
        json.dumps(report,indent=2)+"\n", encoding="utf-8")
    print(json.dumps({k:v for k,v in report.items() if k not in
          ["gap_leading_minor_signs","certificates"]},indent=2))
    if not passed:
        print(certificates[-1])


if __name__=="__main__":
    main()
