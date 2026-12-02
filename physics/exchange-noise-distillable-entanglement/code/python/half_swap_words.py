"""Bounded falsification of multiplicity PPT under unmonitored half swaps.

The channels are exact mixtures, not postselected measurements. State deduplication
uses integer pairing weights; floating point is used only for entanglement checks.
"""
import schur_dynamics as sd
from singlet_dynamics import *
from collections import deque

L=8
MAX_DEPTH=12
MAX_STATES=20000
RANDOM_WORDS=128
RANDOM_LENGTH=96
SEED=20261104
OUT=ROOT/'results/half_swap_words_2026-11-04.json'

def matchings(sites):
    if not sites:
        yield ()
        return
    a=sites[0]
    for b in sites[1:]:
        for rest in matchings([x for x in sites[1:] if x!=b]):
            yield ((a,b),)+rest

def canonical(pairs):
    return tuple(sorted(tuple(sorted(p)) for p in pairs))

def transformed(pairing,bond):
    def sw(i):return bond+1 if i==bond else bond if i==bond+1 else i
    return canonical([(sw(a),sw(b)) for a,b in pairing])

def integer_step(counts,perm):
    # The permutation is an involution. New normalization doubles unless the
    # numerator has a common factor two, which is removed exactly.
    v=tuple(c+counts[k] for c,k in zip(counts,perm))
    while not any(c&1 for c in v):v=tuple(c//2 for c in v)
    return v

def summarize(rho,R,blocks):
    x=R.T@rho@R;minimum=1.;maxratio=0.;pinched=0.;bound=0.;rows=[];ratios=[]
    for j,(a,b,m) in blocks.items():
        pj=float(np.trace(x[a:b,a:b]));bound+=(2*j+1)*pj
        pt=x[a:b,a:b].reshape(m,m,m,m).transpose(0,3,2,1).reshape(m*m,m*m)
        ev=np.linalg.eigvalsh((pt+pt.T)/2)
        minimum=min(minimum,float(ev[0]));pinched+=(2*j+1)*abs(ev).sum()
        rows.append(dict(j=j,p=pj,min_pt_eigenvalue=float(ev[0])))
        for k,(c,d,n) in blocks.items():
            if k<=j:continue
            pk=float(np.trace(x[c:d,c:d]));denom=float(np.sqrt(max(0.,pj*pk)))
            if denom<=1e-8:continue
            cross=x[a:b,c:d].reshape(m,m,n,n).transpose(0,3,2,1).reshape(m*n,m*n)
            value=float(np.linalg.svd(cross,compute_uv=False).sum())
            ratio=value/denom;maxratio=max(maxratio,ratio)
            ratios.append(dict(j=j,k=k,denominator=denom,pt_trace_norm=value,ratio=ratio))
    return dict(minimum_pt=minimum,max_resolved_ratio=maxratio,
        multiplicity_excess=float(np.log(pinched/bound)),blocks=rows,ratios=ratios)

def main():
    start=time.perf_counter();pairs=list(matchings(list(range(L))))
    lookup={p:i for i,p in enumerate(pairs)}
    permutations=[tuple(lookup[transformed(p,b)] for p in pairs) for b in range(L-1)]
    assert len(pairs)==105
    for perm in permutations:assert all(perm[perm[i]]==i for i in range(105))
    basis=[x for x in range(2**L) if x.bit_count()==L//2]
    _,U=sd.young_basis(L,basis)
    d,ps,R,blocks,init=sd.setup_schur(L)
    # Pair labels are sites from LEFT; the old setup enumerates swaps from LSB.
    left_swaps=[p.toarray() for p in reversed(ps)]
    vb=[]
    for pairing in pairs:
        v=[]
        for x in basis:
            coeff=1.
            for a,b in pairing:
                ua=(x>>(L-1-a))&1;ub=(x>>(L-1-b))&1
                if ua==ub:coeff=0.;break
                coeff*=1. if ua else -1.
            v.append(coeff/2**(L/4))
        v=np.array(v);assert abs(v@v-1)<1e-12
        vb.append(U.T@v)
    vb=np.array(vb);dens=np.einsum('ia,ib->iab',vb,vb)
    init_pair=canonical([(i,i+1) for i in range(0,L,2)])
    initial=tuple(1 if i==lookup[init_pair] else 0 for i in range(105))
    e=np.eye(d)[init];assert np.linalg.norm(dens[lookup[init_pair]]-np.outer(e,e))<1e-12
    # Independently verify the pairing action for every swap and pairing.
    generator_error=0.
    for p,perm in zip(left_swaps,permutations):
        moved=np.einsum('ab,ibc,cd->iad',p,dens,p)
        generator_error=max(generator_error,float(np.max(abs(moved-dens[list(perm)]))))
    assert generator_error<1e-12

    def matrix(counts):
        weights=np.array([float(c) for c in counts]);weights/=weights.sum()
        return np.einsum('i,iab->ab',weights,dens)

    best_pt=None;best_ratio=None;failed=None;tested=0
    def evaluate(counts,word,mode):
        nonlocal best_pt,best_ratio,failed,tested
        rho=matrix(counts);diag=summarize(rho,R,blocks);tested+=1
        record=dict(word=list(word),word_length=len(word),mode=mode,diagnostics=diag,
            counts=list(counts),denominator=sum(counts))
        if best_pt is None or diag['minimum_pt']<best_pt['diagnostics']['minimum_pt']:best_pt=record
        if best_ratio is None or diag['max_resolved_ratio']>best_ratio['diagnostics']['max_resolved_ratio']:best_ratio=record
        if diag['minimum_pt']<-1e-9 or diag['max_resolved_ratio']>1+1e-6:
            failed=record
            return True
        return False

    seen={initial};queue=deque([(initial,())]);depths={};budget_hit=False
    evaluate(initial,(),'bfs')
    while queue and failed is None:
        counts,word=queue.popleft()
        if len(word)>=MAX_DEPTH:continue
        for b,perm in enumerate(permutations):
            nxt=integer_step(counts,perm)
            if nxt in seen:continue
            if len(seen)>=MAX_STATES:budget_hit=True;break
            seen.add(nxt);w=word+(b+1,);depths[len(w)]=depths.get(len(w),0)+1
            queue.append((nxt,w))
            if evaluate(nxt,w,'bfs'):break
        if budget_hit:break
        if tested%1000==0:print('BFS checked',tested,'depth',len(word),flush=True)
    bfs_count=len(seen)
    print('BFS finished:',bfs_count,'budget_hit',budget_hit,'failure',failed is not None,flush=True)
    rng=np.random.Generator(np.random.PCG64(SEED));random_count=0
    if failed is None:
        for sample in range(RANDOM_WORDS):
            counts=initial;word=[]
            for step in range(RANDOM_LENGTH):
                b=int(rng.integers(L-1));word.append(b+1);counts=integer_step(counts,permutations[b])
                if (step+1)%4==0:
                    random_count+=1
                    if evaluate(counts,tuple(word),'random'):break
            if failed is not None:break
    selected=failed if failed is not None else best_ratio
    # Direct physical evolution is independent of the pairing-mixture builder.
    rho_phys=np.outer((U@e),(U@e));idx={x:i for i,x in enumerate(basis)}
    for b in selected['word']:
        bit=L-1-b
        perm=np.array([idx[flip(x,bit,bit+1)] for x in basis])
        rho_phys=(rho_phys+rho_phys[np.ix_(perm,perm)])/2
    selected_rho=matrix(selected['counts'])
    residual=float(np.max(abs(rho_phys-U@selected_rho@U.T)))
    assert residual<1e-12
    spinA=total_spin_squared(L//2,list(range(2**(L//2))))
    vals,vecs=np.linalg.eigh(spinA);pinched=np.zeros((2**L,2**L));full=np.zeros_like(pinched)
    full[np.ix_(basis,basis)]=rho_phys
    for j in range(L//4+1):
        vv=vecs[:,abs(vals-j*(j+1))<1e-8]
        proj=np.kron(vv@vv.T,np.eye(2**(L//2)));pinched+=proj@full@proj
    physical_pinched=logneg(pinched,2**(L//2));schur=sd.diagnostics(selected_rho,R,blocks)
    assert abs(physical_pinched-schur['pinched_logneg'])<1e-10
    output=dict(date='2026-11-04',L=L,site_convention='1..8 from left; word lists chronological bonds 1..7',
        model='Pi_b=(id+Ad Swap_b)/2, adjacent singlet product, exact unmonitored channels',
        budget=dict(max_depth=MAX_DEPTH,max_bfs_states=MAX_STATES,random_words=RANDOM_WORDS,
                    random_length=RANDOM_LENGTH,random_check_every=4,seed=SEED,bit_generator='PCG64'),
        tested_count=tested,bfs_unique_distributions=bfs_count,bfs_budget_hit=budget_hit,
        bfs_discoveries_by_depth=depths,random_points=random_count,
        failure=failed,best_minimum_pt=best_pt,best_cross_ratio=best_ratio,
        validation=dict(max_pairing_generator_error=generator_error,
            selected_word_physical_residual=residual,physical_pinched_logneg=physical_pinched,
            selected_schur=schur,selected_density_min_eigenvalue=float(np.linalg.eigvalsh(selected_rho)[0])),
        pairing_order=[[list(pair) for pair in p] for p in pairs],
        elapsed_seconds=time.perf_counter()-start,python=platform.python_version(),
        numpy=np.__version__,scipy=scipy.__version__,
        limitations='Bounded falsification, not a proof or full invariant-cone closure. A failed word would address time-dependent rates only.')
    OUT.write_text(json.dumps(output,indent=2),encoding='utf8')
    print('failure',failed is not None,'min_pt',best_pt['diagnostics']['minimum_pt'],
          'max_ratio',best_ratio['diagnostics']['max_resolved_ratio'],'seconds',output['elapsed_seconds'],flush=True)

if __name__=='__main__':main()
