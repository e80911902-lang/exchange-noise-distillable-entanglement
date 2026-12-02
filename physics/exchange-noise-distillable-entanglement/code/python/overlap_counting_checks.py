"""Predetermined overlap/SR-counting and auxiliary matching checks.

Analytic claims are not inferred from these small finite cases. All classical
ordered-program probabilities, covariances and graph enumerations are rational.
"""
from fractions import Fraction as F
from collections import defaultdict
from itertools import combinations,permutations
from math import log,sqrt,pi
from pathlib import Path
import json,time,platform
import numpy as np
from scipy.linalg import eigh
from scipy import sparse
from scipy.sparse.linalg import expm_multiply
from coherent_rung_checks import valence,rung_state,sign,local_spin

ROOT=Path(__file__).resolve().parents[1]
GATES6=[(0,3,F(3,5)),(1,3,F(1,3)),(2,4,F(2,5)),(0,1,F(1,4)),(3,5,F(1,2)),(0,3,F(2,7)),(1,4,F(4,9))]
GATES8=[(0,4,F(2,3)),(1,4,F(1,3)),(2,5,F(2,5)),(4,6,F(1,4)),(0,1,F(1,5)),(3,7,F(3,7)),(0,5,F(1,2)),(1,4,F(2,7))]

def swap(x,a,b,n):
    aa=n-1-a;bb=n-1-b
    return x^((((x>>aa)^(x>>bb))&1)*((1<<aa)|(1<<bb)))

def law(n,na,gates,reverse=True):
    d={sum(1<<(n-1-i) for i in range(na)):F(1)}
    for a,b,p in (list(reversed(gates)) if reverse else gates):
        new=defaultdict(F)
        for x,w in d.items():new[x]+=(1-p)*w;new[swap(x,a,b,n)]+=p*w
        d={x:w for x,w in new.items() if w}
    assert sum(d.values())==1
    return d

def initial(n):
    if n==6:return rung_state({p:sign(p) for p in permutations(range(3))},3)
    v=valence(4,[(0,1),(2,3),(4,5),(6,7)])+1j*valence(4,[(0,4),(1,5),(2,6),(3,7)])-F(2,3)*valence(4,[(0,2),(1,3),(4,6),(5,7)])
    v=np.asarray(v,dtype=complex);return v/np.linalg.norm(v)

def count_data(n,na,d,exact=True):
    conv=F if exact else float
    eta={x:[(x>>(n-1-i))&1 for i in range(n)] for x in d}
    u=[sum((w*eta[x][i] for x,w in d.items()),conv(0)) for i in range(n)]
    cov=[[sum((w*eta[x][i]*eta[x][j] for x,w in d.items()),conv(0))-u[i]*u[j] for j in range(n)] for i in range(n)]
    weights={(i,j):-cov[i][j] for i,j in combinations(range(n),2)}
    H=sum(x*(1-x) for x in u);W=sum(weights.values())
    tol=0 if exact else 1e-11
    assert min(weights.values())>=-tol and abs(2*W-H)<=tol
    assert all(abs(sum(cov[i]))<=tol and cov[i][i]<=.25+tol for i in range(n))
    rows=[];cache={}
    for upsites in combinations(range(n),n//2):
        U=sum(1<<(n-1-i) for i in upsites);coef=[conv(0)]*(na+1)
        for x,w in d.items():coef[(x&U).bit_count()]+=w
        mean=sum(k*p for k,p in enumerate(coef));var=sum((k-mean)**2*p for k,p in enumerate(coef))
        graphvar=sum(w for (i,j),w in weights.items() if ((U>>(n-1-i))&1)!=((U>>(n-1-j))&1))
        assert abs(var-graphvar)<=tol
        atom_bound=min(1.,sqrt(pi/(8*float(var)))) if var>0 else 1.
        assert max(map(float,coef))<=atom_bound+1e-11
        cache[U]=coef
        rows.append(dict(up_mask=U,coefficients=[str(v) for v in coef],mean=str(mean),variance=str(var),
                         covariance_graph_variance=str(graphvar),variance_identity_exact=bool(exact)))
    return dict(N=n,A=list(range(na)),u=[str(x) for x in u],H=str(H),W=str(W),
        covariance=[[str(v) for v in row] for row in cov],
        weights=[(i,j,str(w)) for (i,j),w in weights.items()],subset_PGFs=rows),cache

def from_counts(v,n,na,cache):
    p=defaultdict(float);mask=(1<<n)-1
    for x,w in enumerate(abs(v)**2):
        if w<1e-28:continue
        U=mask^x
        for k,c in enumerate(cache[U]):p[2*k-na]+=float(w)*float(c)
    ss=list(range(na%2,min(na,n-na)+1,2))
    return ss,[(s+1)*(p[s]-p[s+2]) for s in ss],dict(p)

def quantum_program(n,na,gates,cache,wrong):
    v=initial(n);rho=np.outer(v,v.conj())
    for a,b,p in gates:
        perm=[swap(x,a,b,n) for x in range(2**n)]
        rho=(1-float(p))*rho+float(p)*rho[np.ix_(perm,perm)]
    ss,pred,mag=from_counts(v,n,na,cache)
    j2=sum(j@j for j in local_spin(na));ev,U=eigh(j2);observed=[]
    for s in ss:
        vec=U[:,abs(ev-s*(s+2)/4)<1e-10]
        observed.append(float(np.trace(np.kron(vec@vec.conj().T,np.eye(2**(n-na)))@rho).real))
    observedmag=defaultdict(float)
    for x,w in enumerate(rho.diagonal().real):observedmag[na-2*(x>>(n-na)).bit_count()]+=w
    error=max(abs(a-b) for a,b in zip(observed,pred));assert error<1e-10
    magerr=max(abs(mag.get(z,0)-observedmag.get(z,0)) for z in set(mag)|set(observedmag));assert magerr<1e-10
    _,bad,_=from_counts(v,n,na,wrong)
    return dict(twice_j=ss,observed_pj=observed,reverse_counting_pj=pred,max_pj_error=error,
        max_magnetization_error=magerr,incorrect_forward_pj=bad,
        incorrect_forward_error=max(abs(a-b) for a,b in zip(observed,bad)),
        B_D=sum(p*log(s+1) for p,s in zip(observed,ss)),B_N=log(sum(p*(s+1) for p,s in zip(observed,ss)))),rho,v

def graphs():
    cases=[('triangle',4,[(i,j,F(1,8)) for i,j in combinations(range(3),2)]),
           ('complete',4,[(i,j,F(1,12)) for i,j in combinations(range(4),2)]),
           ('star',5,[(0,j,F(1,16)) for j in range(1,5)]),
           ('path',4,[(0,1,F(1,12)),(1,2,F(1,8)),(2,3,F(1,16))])]
    output=[]
    for name,n,edges in cases:
        W=sum(w for a,b,w in edges);degrees=[sum(w for a,b,w in edges if i in [a,b]) for i in range(n)]
        assert max(degrees)<=F(1,4);dist=[];card=[];q=[F(0)]*len(edges)
        for mask in range(1<<len(edges)):
            prob=F(1);ds=[0]*n
            for e,(a,b,w) in enumerate(edges):
                prob*=w if (mask>>e)&1 else 1-w
                if (mask>>e)&1:ds[a]+=1;ds[b]+=1
            kept=[e for e,(a,b,w) in enumerate(edges) if (mask>>e)&1 and ds[a]==ds[b]==1]
            for e in kept:q[e]+=prob
            card.append(len(kept));dist.append(dict(mask=mask,probability=str(prob),kept_indices=kept,K=len(kept)))
        mean=sum(F(row['probability'])*row['K'] for row in dist)
        var=sum(F(row['probability'])*(row['K']-mean)**2 for row in dist)
        assert mean>=W/2 and var<=4*W
        assert all(w/2<=a<=w for a,(_,_,w) in zip(q,edges))
        flip=max(abs(card[mask]-card[mask^(1<<e)]) for mask in range(len(card)) for e in range(len(edges)))
        assert flip<=2
        minslack=1.
        for sigma in range(1<<n):
            R=sum(w for a,b,w in edges if ((sigma>>a)&1)!=((sigma>>b)&1))
            rhs=0.
            for row in dist:
                rm=sum(((sigma>>edges[e][0])&1)!=((sigma>>edges[e][1])&1) for e in row['kept_indices'])
                rhs+=float(F(row['probability']))*log(1+rm)
            minslack=min(minslack,log(1+float(R))-rhs)
        assert minslack>=-1e-12
        output.append(dict(name=name,N=n,edges=[(a,b,str(w)) for a,b,w in edges],W=str(W),
            degrees=list(map(str,degrees)),kept_marginals=list(map(str,q)),mean_K=str(mean),variance_K=str(var),
            maximum_single_flip_change=flip,minimum_log_Jensen_slack=minslack,full_sampling_law=dist))
    return output

def continuous():
    n=8;na=4;t=.4;rates=[.7,1.1,.4,1.3,.8,.5,.9];basis=[x for x in range(256) if x.bit_count()==4];idx={x:i for i,x in enumerate(basis)};D=len(basis)
    G=sparse.csr_matrix((D,D));L=sparse.csr_matrix((D*D,D*D));Q=np.zeros((n,n))
    for a,rate in enumerate(rates):
        b=a+1;perm=[idx[swap(x,a,b,n)] for x in basis]
        P=sparse.csr_matrix((np.ones(D),(range(D),perm)),shape=(D,D))
        G+=rate*(P-sparse.eye(D));L+=rate*(sparse.kron(P,P,format='csr')-sparse.eye(D*D))
        Q[a,a]-=rate;Q[b,b]-=rate;Q[a,b]+=rate;Q[b,a]+=rate
    f=sum(1<<(n-1-i) for i in range(na));p0=np.zeros(D);p0[idx[f]]=1
    prob=expm_multiply(t*G,p0);distribution={x:float(p) for x,p in zip(basis,prob)}
    data,cache=count_data(n,na,distribution,exact=False)
    vals,U=eigh(Q);one=U@(np.exp(t*vals)*(U.T@np.r_[np.ones(na),np.zeros(n-na)]))
    assert max(abs(float(x)-u) for x,u in zip(data['u'],one))<1e-10
    v=initial(n);rho=expm_multiply(t*L,np.outer(v[basis],v[basis].conj()).ravel()).reshape(D,D)
    ss,pred,mag=from_counts(v,n,na,cache);j2=sum(j@j for j in local_spin(na));ev,U=eigh(j2);observed=[]
    for s in ss:
        q=U[:,abs(ev-s*(s+2)/4)<1e-10];P=np.kron(q@q.conj().T,np.eye(16))[np.ix_(basis,basis)]
        observed.append(float(np.trace(P@rho).real))
    err=max(abs(a-b) for a,b in zip(observed,pred));assert err<1e-10
    return dict(N=n,A=list(range(na)),rates=rates,t=t,H=data['H'],twice_j=ss,observed_pj=observed,
                exclusion_counting_pj=pred,max_error=err,minimum_exclusion_probability=float(min(prob))),rho

if __name__=='__main__':
    start=time.perf_counter();ordered=[];snap={}
    for n,gates in [(6,GATES6),(8,GATES8)]:
        na=n//2;d=law(n,na,gates);data,cache=count_data(n,na,d);_,wrong=count_data(n,na,law(n,na,gates,False))
        # Independent one-particle forward product, then transpose at the cut.
        P=[[F(i==j) for j in range(n)] for i in range(n)]
        for a,b,p in gates:
            ra,rb=P[a][:],P[b][:];P[a]=[(1-p)*x+p*y for x,y in zip(ra,rb)];P[b]=[p*x+(1-p)*y for x,y in zip(ra,rb)]
        u=[sum(P[j][i] for j in range(na)) for i in range(n)];assert u==list(map(F,data['u']))
        quantum,rho,v=quantum_program(n,na,gates,cache,wrong)
        data.update(gates=[(a,b,str(p)) for a,b,p in gates],quantum=quantum,
                    exact_eta_law=[(x,str(w)) for x,w in d.items()])
        ordered.append(data);snap[f'N{n}_rho']=rho;snap[f'N{n}_initial']=v
    continuous_result,rho=continuous();snap['continuous_rho_Sz0']=rho
    out=dict(date_local='2026-11-04',scope='Preset rational/quantum checks of an analytic arbitrary-program theorem; no priority or general-PPT assertion.',
        ordered_cases=ordered,subset_PGF_count=sum(len(x['subset_PGFs']) for x in ordered),auxiliary_graphs=graphs(),
        continuous_holdout=continuous_result,all_preset_checks_passed=True,seconds=time.perf_counter()-start,
        python=platform.python_version(),numpy=np.__version__)
    (ROOT/'results/overlap_counting_checks.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    np.savez_compressed(ROOT/'results/overlap_quantum_states.npz',**snap)
    print(json.dumps(dict(all_passed=True,PGFs=out['subset_PGF_count'],graphs=len(out['auxiliary_graphs']),
        max_ordered_quantum_error=max(c['quantum']['max_pj_error'] for c in ordered),
        wrong_forward_errors=[c['quantum']['incorrect_forward_error'] for c in ordered],
        continuous_error=continuous_result['max_error'],seconds=out['seconds'])))
