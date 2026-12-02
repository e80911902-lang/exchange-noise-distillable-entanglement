"""Preset independent quantum checks; no claim of a finite-size proof of scaling."""
from pathlib import Path
from itertools import product, permutations, combinations
from math import comb, log, sqrt, pi
import json, platform, time
import numpy as np
from scipy.linalg import eigh, expm

ROOT=Path(__file__).resolve().parents[1]
SX=np.array([[0,1],[1,0]],complex)/2
SY=np.array([[0,-1j],[1j,0]],complex)/2
SZ=np.diag([.5,-.5]).astype(complex)
SPINS=[SX,SY,SZ]
S=np.array([0,1,-1,0],complex)/sqrt(2)
T=[np.array([-1,0,0,1],complex)/sqrt(2),
   1j*np.array([1,0,0,1],complex)/sqrt(2),
   np.array([0,1,1,0],complex)/sqrt(2)]

def kron_all(xs):
    out=np.array([1.],complex)
    for x in xs:out=np.kron(out,x)
    return out

def reorder(v,m):
    # Source a1,b1,a2,b2,...; physical basis A first, then B.
    ind=[]
    for x in range(4**m):
        bits=[(x>>(2*m-1-i))&1 for i in range(2*m)]
        y=0
        for a,b in zip(bits[:m],bits[m:]):y=4*y+2*a+b
        ind.append(y)
    return v[ind]

def rung_state(coeff,m):
    v=sum((c*kron_all([T[i] for i in inds]) for inds,c in coeff.items()),np.zeros(4**m,complex))
    v=reorder(v,m)
    return v/np.linalg.norm(v)

def sign(p):
    return (-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))

def valence(m,pairs):
    out=np.zeros(4**m,complex)
    for x in range(4**m):
        a=1.
        for i,j in pairs:
            bi=(x>>(2*m-1-i))&1;bj=(x>>(2*m-1-j))&1
            if bi==bj:a=0.;break
            a*=1 if bi==0 else -1
        out[x]=a
    return out/np.linalg.norm(out)

def local_spin(m):
    return [sum((kron_all([s if i==j else np.eye(2) for i in range(m)]) for j in range(m)),
                np.zeros((2**m,2**m),complex)) for s in SPINS]

def conditional_magnetization(v,m,ps):
    total={}; rows=[]; rlaw={}
    for x,prob in enumerate(abs(v)**2):
        if prob<1e-28:continue
        bits=[(x>>(2*m-1-i))&1 for i in range(2*m)]
        assert sum(bits)==m
        anti=[i for i in range(m) if bits[i]!=bits[m+i]]
        variance=sum(ps[i]*(1-ps[i]) for i in anti)
        dist={0:1.}
        for i in anti:
            sig=1-2*bits[i];nxt={}
            for z,w in dist.items():
                for new,c in [(z+sig,1-ps[i]),(z-sig,ps[i])]:nxt[new]=nxt.get(new,0)+w*c
            dist=nxt
        observed_var=sum(w*z*z/4 for z,w in dist.items())-(sum(w*z/2 for z,w in dist.items()))**2
        assert abs(observed_var-variance)<1e-12
        fourier_bound=min(1.,sqrt(pi/(8*variance))) if variance>0 else 1.
        assert max(dist.values())<=fourier_bound+1e-12
        for z,w in dist.items():total[z]=total.get(z,0)+prob*w
        rlaw[len(anti)]=rlaw.get(len(anti),0)+prob
        rows.append(dict(configuration=x,probability=float(prob),antiparallel_count=len(anti),
                         conditional_variance=variance,mean_magnetization=sum(w*z/2 for z,w in dist.items()),
                         max_atom=max(dist.values()),fourier_atom_bound=fourier_bound))
    return total,rlaw,rows

def qspin(r,s):
    k=(r-s)//2
    if s>r or (r-s)%2:return 0.
    return (s+1)*(comb(r,k)-(comb(r,k-1) if k>=1 else 0))/2**r

def run_case(name,v,m,ps):
    dim=4**m;rho=np.outer(v,v.conj());initial=rho.copy()
    jloc=local_spin(m);j2=sum(j@j for j in jloc)
    # A and B contributions; singlet check without a representation basis.
    residual=max(np.linalg.norm((np.kron(j,np.eye(2**m))+np.kron(np.eye(2**m),j))@v) for j in jloc)
    assert residual<1e-10
    for i,p in enumerate(ps):
        idx=np.arange(dim);aa=2*m-1-i;bb=m-1-i
        swap=idx^((((idx>>aa)^(idx>>bb))&1)*((1<<aa)|(1<<bb)))
        rho=(1-p)*rho+p*rho[np.ix_(swap,swap)]
    classical,rlaw,rows=conditional_magnetization(v,m,ps)
    magnet={z:0. for z in range(-m,m+1,2)}
    for x,p in enumerate(rho.diagonal().real):
        az=x>>m;z=m-2*az.bit_count();magnet[z]+=p
    mag_error=max(abs(magnet[z]-classical.get(z,0)) for z in magnet)
    ev,U=eigh(j2);ss=list(range(m%2,m+1,2));pj=[]
    for s in ss:
        vec=U[:,abs(ev-s*(s+2)/4)<1e-10];proj=vec@vec.conj().T
        pj.append(float(np.trace(np.kron(proj,np.eye(2**m))@rho).real))
    reconstructed=[(s+1)*(classical.get(s,0)-classical.get(s+2,0)) for s in ss]
    err=max(abs(a-b) for a,b in zip(pj,reconstructed));assert max(mag_error,err)<1e-10
    if all(p==.5 for p in ps):
        kernel=[sum(w*qspin(r,s) for r,w in rlaw.items()) for s in ss]
        assert max(abs(a-b) for a,b in zip(pj,kernel))<1e-10
    else:kernel=None
    heat=2*sum(p*(1-p) for p in ps)
    second=sum(p*s*(s+2)/4 for p,s in zip(pj,ss));assert second>=heat/2-1e-10
    bd=sum(p*log(s+1) for p,s in zip(pj,ss));bn=log(sum(p*(s+1) for p,s in zip(pj,ss)))
    pt=rho.reshape(2**m,2**m,2**m,2**m).transpose(0,3,2,1).reshape(dim,dim)
    en=log(np.abs(eigh(pt,eigvals_only=True)).sum());assert en>=bn-1e-10
    # Independent rotations: compare weighted R distributions on x,y,z and a generic axis.
    weights=np.array([p*(1-p) for p in ps]);laws=[]
    for axis in [np.array([1.,0,0]),np.array([0.,1,0]),np.array([0.,0,1]),np.array([1.,2,3])/sqrt(14)]:
        normal=np.cross([0.,0,1.],axis);ang=np.arccos(axis[2])
        u=np.eye(2) if np.linalg.norm(normal)<1e-12 else expm(-1j*ang*sum(a*s for a,s in zip(normal/np.linalg.norm(normal),SPINS)))
        rot=kron_all([u]* (2*m));vr=rot@v;law={}
        for x,w in enumerate(abs(vr)**2):
            r=sum(weights[i] for i in range(m) if ((x>>(2*m-1-i))&1)!=((x>>(m-1-i))&1))
            key=round(r,14);law[key]=law.get(key,0)+w
        laws.append(law)
    axis_error=max(abs(a.get(k,0)-laws[2].get(k,0)) for a in laws for k in set(a)|set(laws[2]))
    assert axis_error<1e-10
    pure_unchanged=bool(np.linalg.norm(rho-initial)<1e-10)
    spectrum=eigh(v.reshape(2**m,2**m)@v.reshape(2**m,2**m).conj().T,eigvals_only=True)
    ed_pure=sum(-x*log(x) for x in spectrum if x>1e-12) if pure_unchanged else None
    rec=dict(name=name,m=m,ps=ps,H=heat,second_spin_moment=second,
             initial_singlet_residual=float(residual),twice_j=ss,pj=pj,
             pj_from_independent_classical_M=reconstructed,fair_r_kernel=kernel,
             r_distribution=rlaw,magnetization_error=mag_error,pj_error=err,
             weighted_axis_distribution_error=axis_error,B_D=bd,B_N=bn,E_N=en,
             channel_preserves_pure_input=pure_unchanged,E_D_if_pure=ed_pure,
             conditional_rows=rows)
    return rec,rho

def main():
    start=time.perf_counter()
    pair=rung_state({(a,a):1 for a in range(3)},2)
    trimer=rung_state({p:sign(p) for p in permutations(range(3))},3)
    prod=rung_state({(a,a,b,b):1 for a,b in product(range(3),repeat=2)},4)
    sym=rung_state({(a,b,c,d):int(a==b and c==d)+int(a==c and b==d)+int(a==d and b==c)
                    for a,b,c,d in product(range(3),repeat=4)},4)
    rvb=valence(4,[(0,1),(2,3),(4,5),(6,7)])+1j*valence(4,[(0,4),(1,5),(2,6),(3,7)])-2/3*valence(4,[(0,2),(1,3),(4,6),(5,7)])
    rvb/=np.linalg.norm(rvb)
    cases=[];snap={};nonuniform=[.2,1/3,.4,.25]
    for name,v,m in [('triplet_pair',pair,2),('known_trimer',trimer,3),('two_triplet_pairs',prod,4),('symmetric_spin1_singlet',sym,4),('complex_RVB',rvb,4)]:
        for label,ps in [('fair',[.5]*m),('nonuniform',nonuniform[:m])]:
            rec,rho=run_case(name+'_'+label,v,m,ps);cases.append(rec)
            snap[name+'_'+label]=rho
    assert abs(cases[0]['second_spin_moment']-.5)<1e-12 and cases[0]['H']==1
    assert abs(cases[2]['E_D_if_pure']-log(4))<1e-10
    # Independent 4-dimensional check of the weak-projector norm ingredient.
    ps=np.outer(S,S.conj());trip=np.stack(T,axis=1);weak=[];K=4
    axes=[np.array([1,t,t*t])/np.linalg.norm([1,t,t*t]) for t in np.arange(1,K+1)/K]
    for inds in combinations(range(K),3):
        ns=[axes[i] for i in inds];frame=sum(np.outer(n,n) for n in ns)
        v=eigh(frame,eigvals_only=True)[0];assert v>=16/(243*K**6)-1e-12
        for lam in [.25,1.]:
            a=np.eye(4,dtype=complex)
            for power,n in zip([1,2,3],ns):
                q=ps+trip@np.outer(n,n)@trip.conj().T
                a=(np.eye(4)-(1-np.exp(-lam*power))*q)@a
            norm=np.linalg.svd(a,compute_uv=False)[0];bound=np.exp(-(1-np.exp(-lam))*v/12)
            assert norm<=bound+1e-12
            weak.append(dict(axes=inds,lambda_value=lam,norm=float(norm),proved_upper=float(bound)))
    out=dict(date='2026-11-04',scope='Preset checks of the coherent-input theorem; no proof by finite sampling and no general-overlapping-program assertion.',
             cases=cases,weak_contraction_checks=weak,all_preset_checks_passed=True,
             seconds=time.perf_counter()-start,python=platform.python_version(),numpy=np.__version__)
    (ROOT/'results/coherent_rung_checks.json').write_text(json.dumps(out,indent=2),encoding='utf-8')
    np.savez_compressed(ROOT/'results/coherent_rung_quantum_states.npz',**snap)
    print(json.dumps(dict(all_preset_checks_passed=True,cases=len(cases),
        max_pj_error=max(c['pj_error'] for c in cases),max_axis_error=max(c['weighted_axis_distribution_error'] for c in cases),
        trimer_ED=cases[2]['E_D_if_pure'],seconds=out['seconds'])))

if __name__=='__main__':main()
