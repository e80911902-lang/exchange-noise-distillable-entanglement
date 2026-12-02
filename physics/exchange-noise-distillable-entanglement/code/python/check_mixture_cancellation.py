"""Finite readout of covering-label Holevo loss at nested cell and window twirls."""
import json
import os
from pathlib import Path

for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

import numpy as np
import scipy
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

from quantum_entropy_upper_checks import covering_density, matrix_entropy
from half_swap_words import matchings, transformed


def generator_and_pure_states(n):
    covers = list(matchings(list(range(n))))
    index = {c:i for i,c in enumerate(covers)}
    basis = [x for x in range(1<<n) if x.bit_count()==n//2]
    # Singlet rays from all coverings span the support; use their SVD only to compress.
    vectors=[]
    for cover in covers:
        v=np.zeros(1<<n)
        for choice in range(1<<len(cover)):
            x=sum(1<<bond[(choice>>i)&1] for i,bond in enumerate(cover))
            v[x]=(-1)**choice.bit_count()*2**(-len(cover)/2)
        vectors.append(v[basis])
    V=np.column_stack(vectors); U,ev,_=np.linalg.svd(V,full_matrices=False)
    U=U[:,ev>1e-9]; V=U.T@V
    pure=np.einsum('ic,jc->cij',V,V)
    perm=np.array([[index[transformed(c,e)] for c in covers] for e in range(n-1)])
    nc=len(covers); gen=sparse.coo_matrix((np.ones(perm.size),(perm.ravel(),np.tile(np.arange(nc),n-1))),shape=(nc,nc)).tocsr()-(n-1)*sparse.eye(nc,format='csr')
    init=np.zeros(nc);init[index[tuple((i,i+1) for i in range(0,n,2))]]=1
    if n==6:
        for c,state in zip(covers,pure):
            other=U.T@covering_density(n,c)[np.ix_(basis,basis)]@U
            assert np.linalg.norm(other-state)<1e-12
    return pure,perm,gen,init


def orbits(perm,edges):
    seen=set(); groups=[]
    for i in range(perm.shape[1]):
        if i in seen: continue
        members={i}; queue=[i]
        while queue:
            j=queue.pop()
            for e in edges:
                k=int(perm[e,j]);
                if k not in members: members.add(k);queue.append(k)
        groups.append(sorted(members)); seen.update(members)
    return groups


def twirls(pure,perm,edges):
    result=np.empty_like(pure); entropies=np.zeros(len(pure))
    for ids in orbits(perm,edges):
        value=pure[ids].mean(axis=0);result[ids]=value;entropies[ids]=matrix_entropy(value)
    return result,entropies


def run(n,times):
    states,perm,gen,initial=generator_and_pure_states(n); rows=[]
    laws=[expm_multiply(s*gen,initial) if s!=0 else initial for s in times]
    laws+= [np.ones(len(initial))/len(initial)]
    for start in sorted({0,(n-4)//2}):
        local,el=twirls(states,perm,[start,start+2]);whole,ew=twirls(states,perm,range(start,start+3))
        for s,weights in zip(times+['uniform_stationary'],laws):
            assert min(weights)>-1e-13 and abs(weights.sum()-1)<5e-12
            s_q=matrix_entropy(np.einsum('c,cij->ij',weights,local)); s_j=matrix_entropy(np.einsum('c,cij->ij',weights,whole))
            resolved=float(weights@(ew-el)); unread=s_j-s_q
            chi_q=s_q-float(weights@el);chi_j=s_j-float(weights@ew)
            assert min(unread,chi_q-chi_j)>-5e-12 and abs(resolved-unread-(chi_q-chi_j))<1e-12
            if s==0: assert abs(chi_q)+abs(chi_j)<5e-12
            if s=='uniform_stationary': assert abs(unread)<5e-12
            rows.append(dict(N=n,J_first_site_1_based=start+1,cell_sizes=[2,2],s=s,resolved=resolved,unread=unread,holevo_before=chi_q,holevo_after=chi_j,holevo_loss=chi_q-chi_j,units='nats'))
    return rows


if __name__=='__main__':
    result=sum((run(n,[0,.25,1.,4.,16.]) for n in (6,8,10)),[])
    (Path(__file__).resolve().parents[1] / "results" / 'mixture_cancellation.json').write_text(json.dumps(dict(numpy=np.__version__,scipy=scipy.__version__,rows=result),indent=2)+'\n',encoding='utf-8')
    print([r for r in result if r['N']==10 and r['J_first_site_1_based']==4 and r['s'] in (1.,4.,'uniform_stationary')])
