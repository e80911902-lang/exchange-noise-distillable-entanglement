"""Verify saved N=12 certificates without proposing new Cholesky factors.

Independent checks: int64 limbs rather than binary64 products at fixed steps,
the archived direct-spin/TL Taylor matrix at t=1/5, and a known exact NPT
single-swap control outside the theorem's input.
"""
import gzip
import json
from math import comb
from pathlib import Path
import sys
import time
import numpy as np
from scipy import sparse
from scipy.linalg import eigvalsh
from scipy.sparse.linalg import expm_multiply
from ppt_L12_uniform_certificate import (
    sector_data, matchings, transformed, highest, pt, mat_exact,
    integer_dd_congruence, exact_psd, negative_witness, SCALE)
from exact_ppt_point import coupling_basis

ROOT=Path(__file__).resolve().parents[1]


def build(n):
    ms=list(matchings(list(range(2*n))))
    idx={m:i for i,m in enumerate(ms)}
    maps=np.array([[idx[transformed(m,b)] for m in ms]
                   for b in range(2*n-1)],dtype=np.int32)
    p0=idx[tuple((i,i+1) for i in range(0,2*n,2))]
    return ms,idx,maps,p0,sector_data(n,ms)


def gram_int64(d, weights):
    Y=d["Y"].astype(np.int64)
    b=d["bits"]
    mask=(1<<b)-1
    A=np.zeros((Y.shape[1],Y.shape[1]),dtype=object)
    for shift in range(0,int(max(weights)).bit_length(),b):
        u=(weights>>shift)&mask
        A+=((Y.T@(u[:,None]*Y)).astype(object)<<shift)
    return pt(A,d["d"])


def dominance_int64(M,Q):
    """Verify exact candidate by int64 limbs, alternate to double BLAS."""
    Q=Q.astype(np.int64)
    N=len(Q); qmax=int(abs(Q).max())
    bits=60-(N*N*qmax*qmax).bit_length()
    mask=(1<<bits)-1
    A=abs(M); sign=np.where(M>=0,1,-1)
    V=np.zeros((N,N),dtype=object)
    for shift in range(0,int(A.max()).bit_length(),bits):
        z=(((A>>shift)&mask)*sign).astype(np.int64)
        V+=(((Q@z)@Q.T).astype(object)<<shift)
    return min(2*int(V[i,i])-sum(map(abs,V[i])) for i in range(N))


def holdout12(data, maps, initial):
    n=6; R=len(maps[0]); rows=np.tile(np.arange(R),len(maps))
    G=sparse.csr_matrix((np.ones(len(rows)),(rows,maps.ravel())),shape=(R,R))
    G-=len(maps)*sparse.eye(R)
    v0=np.eye(1,R,initial).ravel()
    p=expm_multiply(.2*G,v0)
    assert min(p)>-1e-13 and abs(sum(p)-1)<1e-12
    basis=[x for x in range(1<<12) if x.bit_count()==6]
    results=[]
    for j in (0,1):
        path=ROOT/f"results/exact_ppt_L12_j{j}_t1over5.json.gz"
        with gzip.open(path,"rt",encoding="utf-8") as f:
            old=json.load(f)
        Bo,_=coupling_basis(n,j,basis)
        G_old=Bo.T@Bo
        den=int(old["common_denominator"])
        A_old=np.array([[int(v)/den for v in r] for r in old["integer_partial_transpose"]])
        d=data[j]; Y=d["Y"]
        A_new=pt(Y.T@(p[:,None]*Y),d["d"])*d["g"]**2
        old_vals=eigvalsh(A_old,G_old)
        new_vals=eigvalsh(A_new,d["errGram"])
        err=float(np.max(abs(old_vals-new_vals)))
        assert err<1e-12 and min(new_vals)>0
        results.append(dict(j=j,maximum_spectrum_difference=err,
                            minimum_physical_pt_eigenvalue=float(min(new_vals))))
    return results


def control8():
    n=4
    ms,idx,maps,initial,data=build(n)
    w=[0]*len(ms); w[initial]=1
    for k in range(25):
        for j,d in data.items():
            ok,_=exact_psd(mat_exact(d,w))
            assert ok
        w=[7*c+sum(w[int(p)] for p in ps) for c,ps in zip(w,maps.T)]
    bad=((0,6),(1,7),(2,3),(4,5))
    vb=np.zeros(len(ms),dtype=np.int64)
    vb[idx[bad]]+=1; vb[idx[transformed(bad,3)]]+=1
    d=data[0]; M=mat_exact(d,vb)
    assert not exact_psd(M)[0] and negative_witness(M)["strictly_negative"]
    ev=float(eigvalsh(M.astype(float)*d["g"]**2/2,d["errGram"])[0])
    assert abs(ev+1/32)<1e-14
    return dict(exact_uniform_prefix_all_sectors=25,
                original_M_prime_half_swap_exactly_rejected=True,
                minimum_pt_negative_control=ev)


def main():
    start=time.perf_counter()
    r=json.loads((ROOT/"results/ppt_L12_uniform_exact_2026-11-05.json").read_text())
    assert r["all_time_proved"]
    ms,idx,maps,initial,data=build(6)
    R=len(ms)
    holdout=holdout12(data,maps,initial)
    controls=control8()
    print("Physical and negative controls passed.",flush=True)
    saved=np.load(ROOT/"results/ppt_L12_integer_congruences_2026-11-05.npz")
    qs={j:{int(k):q for k,q in zip(saved[f"step_{j}"],saved[f"Q_{j}"])} for j in data}
    W=np.zeros(R,dtype=np.int64);W[initial]=SCALE
    V=[0]*R; V[initial]=1
    J=r["l1_tail"]["k"]
    H=[25,63,271,600,J-1]
    alternate=0
    for k in range(J+1):
        if k==J:
            num=2*(R*SCALE-sum(min(R*int(w),SCALE) for w in W))
            assert 132*num<R*SCALE and str(num)==r["l1_tail"]["l1_upper_numerator"]
            break
        miss=SCALE-int(W.sum())
        assert miss==r["rows"][k]["missing"] and 0<=miss<=k*R
        for j,d in data.items():
            rec=r["rows"][k]["sectors"][str(j)]
            if rec["method"].startswith("exact_Bareiss"):
                ok,rank=exact_psd(mat_exact(d,V))
                assert ok and rank==rec["rank"]
                continue
            Q=qs[j][k]
            M=mat_exact(d,W)*d["g"]**2-miss*d["errGram"]
            _,margin=integer_dd_congruence(M,Q)
            assert margin>0 and str(margin)==rec["margin"]
            if k in H:
                A=gram_int64(d,W)*d["g"]**2-miss*d["errGram"]
                assert np.array_equal(M,A)
                assert dominance_int64(A,Q)==margin
                alternate+=1
        W=(11*W+W[maps].sum(axis=0))//22
        if k<60:
            V=[11*c+sum(V[int(p)] for p in ps) for c,ps in zip(V,maps.T)]
    assert alternate==len(H)*len(data)
    report=dict(all_saved_integer_congruences_verified_without_cholesky=True,
                step_count=J, exact_independent_int64_checks=alternate,
                independent_fixed_time_Taylor_comparison=holdout,
                L8_controls=controls, seconds=time.perf_counter()-start)
    (ROOT/"results/ppt_L12_independent_checks_2026-11-05.json").write_text(
        json.dumps(report,indent=2)+"\n",encoding="utf-8")
    print(json.dumps(report,indent=2),flush=True)


if __name__=="__main__":
    main()
