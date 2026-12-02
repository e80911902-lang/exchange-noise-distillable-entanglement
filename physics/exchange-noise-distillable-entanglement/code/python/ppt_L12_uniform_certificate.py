"""Certified all-event PPT test, N=12, uniform nearest-neighbor rates.

Uses exact integer entry sums, even where an IEEE binary64 dot product is
used to accelerate them: both the terms and every possible partial sum are
bounded by 2**52. Approximate Cholesky only proposes an integer congruence.
"""
from itertools import combinations
from math import comb, factorial, gcd
import hashlib
import json
from pathlib import Path
import sys
import time
import numpy as np
from scipy.linalg import cholesky, solve_triangular
from half_swap_words import matchings, transformed

ROOT = Path(__file__).resolve().parents[1]
FIRST_EXACT = 24
MAX_FALLBACK = 60
MAX_K = 4000
SCALE = 1 << 58


def highest(n, j):
    r = n//2-j
    diagrams = []
    for downs in combinations(range(n), r):
        if any(b < 2*i+1 for i,b in enumerate(downs)):
            continue
        stack = []
        pairs = []
        for b in range(n):
            if b in downs:
                pairs.append((stack.pop(),b))
            else:
                stack.append(b)
        diagrams.append((sum(1<<b for b in downs), pairs))
    diagrams.sort()
    d = comb(n,r) - (comb(n,r-1) if r else 0)
    assert len(diagrams)==d
    U = np.zeros((1<<n,d), dtype=np.int64)
    for z, (_, edges) in enumerate(diagrams):
        for mask in range(1<<r):
            bits = sum(1<<edge[0 if (mask>>i)&1 else 1] for i,edge in enumerate(edges))
            U[bits,z] = (-1)**mask.bit_count()
    leading=U[[lead for lead,_ in diagrams],:]
    assert np.array_equal(np.tril(leading),np.eye(d,dtype=np.int64))
    rows = np.arange(1<<n)
    assert not np.any(U[[int(x).bit_count()!=r for x in rows]])
    raise_u=np.zeros_like(U)
    for i in range(n):
        down=rows[(rows>>i)&1==1]
        raise_u[down ^ (1<<i)] += U[down]
    assert not np.any(raise_u)
    vecs=[U]
    for _ in range(2*j):
        new = np.zeros_like(U)
        for i in range(n):
            up = rows[(rows>>i)&1==0]
            new[up | (1<<i)] += vecs[-1][up]
        vecs.append(new)
    B = sum((-1)**k*np.kron(vecs[k],vecs[2*j-k]) for k in range(2*j+1))
    gram=np.kron(U.T@U,U.T@U)
    beta=(2*j+1)*factorial(2*j)**2
    assert np.array_equal(B.T@B,beta*gram)
    return B,d,gram,beta


def sector_data(n, ms):
    maps = np.array([n+i if i<n else i-n for i in range(2*n)])
    inds=np.zeros((len(ms),1<<n),dtype=np.int32)
    signs=np.array([(-1)**x.bit_count() for x in range(1<<n)],dtype=np.int64)
    edges=np.asarray(ms,dtype=np.int32)
    for i in range(n):
        a,b = maps[edges[:,i,0]], maps[edges[:,i,1]]
        opts=np.where((np.arange(1<<n)>>i)&1, a[:,None], b[:,None])
        inds |= (1<<opts).astype(np.int32)
    data = {}
    for j in range(n//2):
        B,d,G,beta=highest(n,j)
        yy=np.concatenate([np.einsum("mki,k->mi",B[inds[p:p+128]],signs)
                           for p in range(0,len(ms),128)])
        g=int(np.gcd.reduce(yy.ravel()))
        assert g>0 and np.all(yy%g==0)
        yy//=g
        bits=52-(len(ms)*int(np.max(abs(yy)))**2).bit_length()
        assert bits>0
        data[j] = dict(Y=yy.astype(np.float64), d=d, errGram=(beta*(1<<n))*G,
                       g=g, bits=bits)
    return data


def pt(a,d):
    return a.reshape(d,d,d,d).transpose(0,3,2,1).reshape(d*d,d*d)


def mat_exact(data, v):
    Y,d,bits=data["Y"],data["d"],data["bits"]
    D=d*d
    mask=(1<<bits)-1
    if isinstance(v,np.ndarray) and v.dtype==np.int64:
        v=np.asarray(v)
    else:
        v=np.array(v,dtype=object)
    nonzero=v>0
    if not nonzero.any():
        return np.zeros((D,D), dtype=object)
    v=v[nonzero]; Y=Y[nonzero]
    out=np.zeros((D,D),dtype=object)
    for shift in range(0,int(max(v)).bit_length(),bits):
        u=((v>>shift)&mask).astype(np.float64)
        f=Y.T@(u[:,None]*Y)
        assert np.all(f==np.rint(f)) and np.max(abs(f)) < 2**53
        out += (f.astype(np.int64).astype(object)<<shift)
    ans=pt(out,d)
    assert np.array_equal(ans,ans.T)
    return ans


def exact_psd(M):
    """Bareiss elimination of positive pivots; a zero pivot needs a zero row."""
    A = [list(map(int,row)) for row in M]
    prev = 1
    rank = 0
    for k in range(len(A)):
        pivot=A[k][k]
        if pivot<0:
            return False,rank
        if pivot==0:
            if any(A[k][k+1:]):
                return False,rank
            continue
        for i in range(k+1,len(A)):
            ik=A[i][k]
            for j in range(i,len(A)):
                t,r=divmod(A[i][j]*pivot-ik*A[j][k],prev)
                assert r==0
                A[i][j]=A[j][i]=t
        prev=pivot
        rank+=1
    return True,rank


def integer_dd_congruence(M, Q=None):
    """Exact Sylvester certificate by integer congruence and Gershgorin."""
    N=len(M)
    if Q is None:
        a=M.astype(np.float64)
        s=float(np.max(abs(a)))
        if not s>0:
            return None,0
        try:
            L=cholesky(a/s, lower=True, check_finite=False)
            inv=solve_triangular(L,np.eye(N),lower=True,check_finite=False)
        except (ValueError,np.linalg.LinAlgError):
            return None,0
        Q=np.rint(inv*((1<<16)/np.max(abs(inv)))).astype(np.int32)
    qmax=int(np.max(abs(Q)))
    b=52-(N*N*qmax*qmax).bit_length()
    assert qmax>0 and b>0
    mask=(1<<b)-1
    A=abs(M)
    sign=np.where(M>=0,1,-1)
    QQ=Q.astype(np.float64)
    V=np.zeros((N,N),dtype=object)
    for shift in range(0,int(np.max(A)).bit_length(),b):
        part=(((A>>shift)&mask)*sign).astype(np.float64)
        C=(QQ@part)@QQ.T
        assert np.max(abs(C))<2**53 and np.all(C==np.rint(C))
        V+=C.astype(np.int64).astype(object)<<shift
    margin=min(2*int(V[i,i])-sum(map(abs,V[i])) for i in range(N))
    return (Q,margin) if margin>0 else (None,margin)


def negative_witness(M):
    vals,vecs=np.linalg.eigh(M.astype(np.float64)/float(np.max(abs(M))))
    w=np.rint(10**7*vecs[:,0]).astype(object)
    w=np.array([int(x) for x in w],dtype=object)
    e=int(w@M@w)
    return dict(approx_scaled_eigenvalue=float(vals[0]), w=w.tolist(), exact_expectation=str(e), strictly_negative=(e<0))


def main():
    start=time.perf_counter()
    n=6
    ms=list(matchings(list(range(2*n))))
    R=len(ms); cat=comb(2*n,n)//(n+1)
    assert R==10395 and cat==132
    idx={m:i for i,m in enumerate(ms)}
    maps=np.array([[idx[transformed(m,b)] for m in ms] for b in range(2*n-1)],dtype=np.int32)
    assert all(np.array_equal(p[p],np.arange(R)) for p in maps)
    E=idx[tuple((i,i+1) for i in range(0,2*n,2))]
    data=sector_data(n,ms)
    for j,d in data.items():
        A=mat_exact(d,np.ones(R,dtype=np.int64))
        assert np.array_equal(cat*d["g"]**2*A,R*d["errGram"])
    print("Exact stationary Schur normalization verified, dimensions",
          {j:d["d"]**2 for j,d in data.items()},flush=True)
    s=2*n-1
    W=np.zeros(R,dtype=np.int64); W[E]=SCALE
    V=[0]*R; V[E]=1
    saved=[]; qlist={j:[] for j in data}; cutoff=None; neg=None
    for k in range(MAX_K+1):
        missing=SCALE-int(W.sum())
        assert 0<=missing<=k*R
        if k>=FIRST_EXACT and k%5==0:
            # Rational upper bound on l1 distance: lower overlap of p with uniform.
            dist_num=2*(R*SCALE-sum(min(R*int(w),SCALE) for w in W))
            if cat*dist_num < R*SCALE:
                cutoff=dict(k=k, l1_upper_numerator=str(dist_num),
                            l1_upper_denominator=str(R*SCALE), bound=float(dist_num/(R*SCALE)))
                break
        row=dict(k=k,missing=int(missing),sectors={})
        for j,d in data.items():
            if k<=FIRST_EXACT:
                A=mat_exact(d,V)
                ok,rank=exact_psd(A)
                if not ok:
                    neg=dict(k=k,j=j,kind="exact coefficient",**negative_witness(A))
                    break
                row["sectors"][j]=dict(method="exact_Bareiss_PSD",rank=rank)
                continue
            A=mat_exact(d,W)*d["g"]**2-missing*d["errGram"]
            Q,m=integer_dd_congruence(A)
            if Q is not None:
                row["sectors"][j]=dict(method="integer_congruence",margin=str(m))
                qlist[j].append((k,Q))
            elif k<=MAX_FALLBACK:
                B=mat_exact(d,V)
                ok,rank=exact_psd(B)
                if not ok:
                    neg=dict(k=k,j=j,kind="exact coefficient",**negative_witness(B))
                    break
                row["sectors"][j]=dict(method="exact_Bareiss_fallback",rank=rank)
            else:
                neg=dict(k=k,j=j,kind="unresolved dyadic sufficient condition",
                         corrected_matrix_margin=str(m),**negative_witness(A))
                break
        saved.append(row)
        if neg:
            break
        W=(s*W+W[maps].sum(axis=0))//(2*s)
        if k<MAX_FALLBACK:
            V=[s*v+sum(V[p] for p in ps) for v,ps in zip(V,maps.T.tolist())]
        if k in (24,60) or k%100==99:
            print("Certified through step",k,"elapsed",round(time.perf_counter()-start,1),flush=True)
    report=dict(scope="L12 j=0,1,2 diagonal multiplicity blocks, uniform nearest-neighbor",
                coefficients=len(saved), exact_prefix=FIRST_EXACT, rate_normalization="2*(L-1)",
                dyadic_scale=str(SCALE), l1_tail=cutoff, failed=neg,
                all_time_proved=cutoff is not None and neg is None,
                dims={j:d["d"] for j,d in data.items()},
                rows=saved, seconds=time.perf_counter()-start)
    f=ROOT/"results/ppt_L12_uniform_exact_2026-11-05.json"
    f.write_text(json.dumps(report,indent=2)+"\n",encoding="utf-8")
    if cutoff:
        cert={}
        for j,qs in qlist.items():
            cert[f"step_{j}"]=np.array([k for k,q in qs],dtype=np.int32)
            cert[f"Q_{j}"]=np.stack([q for k,q in qs])
        np.savez_compressed(ROOT/"results/ppt_L12_integer_congruences_2026-11-05.npz",**cert)
    print(json.dumps({k:v for k,v in report.items() if k!="rows"},indent=2),flush=True)


if __name__=="__main__":
    main()
