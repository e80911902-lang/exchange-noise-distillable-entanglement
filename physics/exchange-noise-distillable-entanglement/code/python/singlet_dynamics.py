"""Unmonitored exchange channel: full negativity vs Schur-spin lower bound.

Independent dual check uses a step-initial SSEP and split initial dimers.
No stochastic trajectories, fitting, or finite-size extrapolation.
"""
import os
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:
    os.environ[key]='1'
from pathlib import Path
from itertools import combinations
from math import comb
import json,time,platform
import numpy as np
import scipy
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

ROOT=Path(__file__).resolve().parents[1]
TIMES=[0.,.01,.05,.2,.5,1.,2.,4.,8.,16.,32.,64.]

def flip(x,i,j):
    return x ^ ((1<<i)|(1<<j)) if ((x>>i)^(x>>j))&1 else x

def total_spin_squared(L,basis):
    lookup={x:i for i,x in enumerate(basis)};D=len(basis)
    mat=np.eye(D)*(3*L/4-L*(L-1)/4)
    for i,j in combinations(range(L),2):
        perm=np.array([lookup[flip(x,i,j)] for x in basis])
        mat[perm,np.arange(D)]+=1
    return mat

def logneg(rho,half):
    pt=rho.reshape(half,half,half,half).transpose(0,3,2,1).reshape(half**2,half**2)
    return float(np.log(np.abs(np.linalg.eigvalsh(pt)).sum()))

def multiplicity(n,j):
    k=n//2-j
    return (comb(n,k) if 0<=k<=n else 0)-(comb(n,k-1) if 0<=k-1<=n else 0)

def run(L):
    start=time.perf_counter();n=L//2
    basis=[sum(1<<i for i in inds) for inds in combinations(range(L),n)]
    lookup={x:i for i,x in enumerate(basis)};D=len(basis);full=2**L;half=2**n
    rr=[];cc=[];srr=[];scc=[];ident=np.arange(D*D)
    for i in range(L-1):
        perm=np.array([lookup[flip(x,i,i+1)] for x in basis])
        rr.extend((perm[:,None]*D+perm[None,:]).ravel());cc.extend(ident)
        srr.extend(perm);scc.extend(range(D))
    G=sparse.csc_matrix((np.ones(len(rr)),(rr,cc)),shape=(D*D,D*D))-(L-1)*sparse.eye(D*D,format='csc')
    K=sparse.csc_matrix((np.ones(len(srr)),(srr,scc)),shape=(D,D))-(L-1)*sparse.eye(D,format='csc')
    psi=np.array([(-1.)**sum((x>>(2*i))&1 for i in range(n))/2**(n/2)
                  if all(((x>>(2*i))&3) in [1,2] for i in range(n)) else 0. for x in basis])
    assert abs(psi@psi-1)<1e-12
    rho=np.outer(psi,psi).ravel();prob=np.zeros(D);prob[lookup[(1<<n)-1]]=1.
    split=np.array([sum((((x>>(2*i))&3) in [1,2]) for i in range(n)) for x in basis])
    assert np.all(split%2==0)
    js=list(range(n//2+1));q=np.zeros((len(js),D))
    for j in js:
        q[j]=[(2*j+1)*multiplicity(int(k),j)/2.**k for k in split]
    assert np.max(abs(q.sum(axis=0)-1))<1e-12
    spinA=total_spin_squared(n,list(range(half)))
    vals,vecs=np.linalg.eigh(spinA);projectors=[]
    for j in js:
        v=vecs[:,abs(vals-j*(j+1))<1e-8]
        projectors.append(np.kron(v@v.T,np.eye(half)))
    S2=total_spin_squared(L,basis);ev,U=np.linalg.eigh(S2);V=U[:,abs(ev)<1e-8]
    d0=comb(L,n)-comb(L,n-1);assert V.shape[1]==d0
    eq=np.zeros((full,full));eq[np.ix_(basis,basis)]=V@V.T/d0
    expected=np.array([multiplicity(n,j)**2/d0 for j in js])
    eq_log=logneg(eq,half);assert abs(eq_log-np.log(expected@(2*np.array(js)+1)))<1e-10
    rows=[];last=0
    for t in TIMES:
        if t>last:
            rho=expm_multiply((t-last)*G,rho);prob=expm_multiply((t-last)*K,prob)
        r=rho.reshape(D,D);embedded=np.zeros((full,full));embedded[np.ix_(basis,basis)]=r
        weights=np.array([np.einsum('ij,ji->',p,embedded) for p in projectors])
        pinch=sum(p@embedded@p for p in projectors)
        lower=float(np.log(weights@(2*np.array(js)+1)))
        en=logneg(embedded,half);ep=logneg(pinch,half)
        pred=q@prob
        row=dict(t=t,logneg=en,pinched_logneg=ep,spin_bound=lower,spin_probabilities=weights.tolist(),
                 dual_spin_probabilities=pred.tolist(),inter_spin_excess=en-ep,multiplicity_excess=ep-lower,
                 dual_error=float(np.max(abs(weights-pred))),mean_split_pairs=float(split@prob),
                 spin_casimir=float(weights@(np.array(js)*(np.array(js)+1))),
                 trace_error=float(abs(np.trace(r)-1)),min_eigenvalue=float(np.linalg.eigvalsh(r)[0]),
                 singlet_leakage=float(abs(np.trace(S2@r))),purity=float(r.ravel()@r.ravel()))
        assert row['dual_error']<1e-10 and en>=ep-1e-10 and ep>=lower-1e-10
        assert abs(row['spin_casimir']-.75*row['mean_split_pairs'])<1e-10
        assert row['min_eigenvalue']>-1e-10 and row['trace_error']<1e-10
        rows.append(row);last=t
    return dict(L=L,dimension=D,liouville_dimension=D*D,a=1.,times=rows,stationary_logneg=eq_log,
                stationary_spin_probabilities=expected.tolist(),elapsed_seconds=time.perf_counter()-start)

if __name__=='__main__':
    out=dict(scope='finite-size exact master equations; no asymptotic exponent claim',
             python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__,randomness=None,cases=[])
    for L in [4,8]:
        r=run(L);out['cases'].append(r)
        print('L',L,'seconds',r['elapsed_seconds'],'equilibrium',r['stationary_logneg'],flush=True)
        for x in r['times']:print(x['t'],x['logneg'],x['spin_bound'],x['inter_spin_excess'],x['multiplicity_excess'],flush=True)
        (ROOT/'results').mkdir(exist_ok=True)
        (ROOT/'results'/'singlet_dynamics.json').write_text(json.dumps(out,indent=2),encoding='utf8')
