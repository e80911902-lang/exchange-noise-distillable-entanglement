"""One fixed-witness test of the known Bruhat-decreasing probability cone.

An exact integer maximum-closure/min-cut calculation, not an SDP and not a
search over physical rates. A negative answer refutes only the larger cone's
implication; a nonnegative answer certifies only the specified witness.
"""
from exact_ppt_point import vectors,link_patterns
from singlet_dynamics import *
from itertools import permutations
from collections import deque
from scipy.sparse.csgraph import maximum_flow
import gzip,hashlib

def unnormalized_matching(pairs):
    out=np.ones(256,dtype=np.int64)
    for x in range(256):
        for a,b in pairs:
            u=(x>>(7-a))&1;v=(x>>(7-b))&1
            if u==v:out[x]=0;break
            out[x]*=1 if u else -1
    return out

def main():
    start=time.perf_counter()
    half_patterns=link_patterns(4)
    vh=vectors(4,half_patterns,list(range(16)))
    adjacent=next(i for i,p in enumerate(half_patterns) if p[0]==((0,1),(2,3)))
    u=vh[:,adjacent];v=2*vh[:,1-adjacent]-u
    assert (u@u,v@v,u@v)==(4,12,0)
    B=np.stack([np.kron(a,b) for a in [u,v] for b in [u,v]],axis=1)
    perms=list(permutations(range(8)));idx={p:i for i,p in enumerate(perms)}
    ys=[];cache={};rr=[];cc=[]
    for i,g in enumerate(perms):
        pairs=tuple(sorted(tuple(sorted((g[k],g[k+1]))) for k in range(0,8,2)))
        if pairs not in cache:
            R=B.T@unnormalized_matching(pairs)
            cache[pairs]=int(R[1]**2+R[2]**2-2*R[0]*R[3])
        ys.append(cache[pairs])
        # All upward Bruhat covers; select upper => select lower.
        for a in range(7):
            for b in range(a+1,8):
                if g[a]<g[b] and not any(g[a]<g[k]<g[b] for k in range(a+1,b)):
                    h=list(g);h[a],h[b]=h[b],h[a]
                    rr.append(idx[tuple(h)]);cc.append(i)
    n=len(perms);source=n;sink=n+1;inf=sum(abs(y) for y in ys)+1
    caps=[inf]*len(rr);cover_count=len(rr)
    for i,y in enumerate(ys):
        if y<0:rr.append(source);cc.append(i);caps.append(-y)
        if y>0:rr.append(i);cc.append(sink);caps.append(y)
    cap=sparse.csr_matrix((np.array(caps,dtype=np.int64),(rr,cc)),shape=(n+2,n+2))
    result=maximum_flow(cap,source,sink,method='dinic')
    residual=(cap-result.flow).tocsr();selected={source};todo=deque([source])
    while todo:
        a=todo.popleft()
        for k in range(residual.indptr[a],residual.indptr[a+1]):
            b=int(residual.indices[k])
            if residual.data[k]>0 and b not in selected:selected.add(b);todo.append(b)
    ideal=sorted(i for i in selected if i<n);iset=set(ideal)
    assert sink not in selected
    assert all(a not in iset or b in iset for a,b in zip(rr[:cover_count],cc[:cover_count]))
    cost=sum(ys[i] for i in ideal)
    assert cost==int(result.flow_value)-sum(max(0,-y) for y in ys)
    # Check conservation, capacities and cut directly with integer arithmetic.
    flow=result.flow
    assert (flow+flow.T).nnz==0
    assert np.all(np.asarray(flow.sum(axis=1)).ravel()[:n]==0)
    assert np.all((cap-flow).data>=0)
    assert int(flow[source,:].sum())==int(result.flow_value)
    cut=sum(c for a,b,c in zip(rr,cc,caps) if a in selected and b not in selected)
    assert cut==int(result.flow_value)
    out=dict(date='2026-11-04',group='S8',permutations=n,covers=cover_count,
        distinct_matchings=len(cache),witness='(|01>-|10>)/sqrt(2), local orthogonal j0 basis norms (4,12)',
        pointwise_witness_denominator=1536,integer_cost=cost,ideal_size=len(ideal),
        mincut=int(result.flow_value),infinite_capacity=inf,
        conclusion='Known Bruhat cone violates this witness' if cost<0 else 'Only this fixed witness is nonnegative on the known Bruhat cone; not a matrix PPT proof.',
        physical_reachability='Not established for minimizing law; this is a relaxed-cone calculation.',
        elapsed_seconds=time.perf_counter()-start,python=platform.python_version(),numpy=np.__version__,scipy=scipy.__version__)
    with gzip.open(ROOT/'results/bruhat_witness_certificate.json.gz','wt',encoding='utf8') as f:
        json.dump(dict(summary=out,weights=ys,selected_permutation_indices=ideal,
            permutations=perms,capacity_rows=rr,capacity_columns=cc,capacities=caps,
            flow_rows=flow.tocoo().row.tolist(),flow_columns=flow.tocoo().col.tolist(),
            flow_data=flow.tocoo().data.tolist()),f)
    (ROOT/'results/bruhat_witness_summary.json').write_text(json.dumps(out,indent=2),encoding='utf8')
    print(json.dumps(out,indent=2))

if __name__=='__main__':main()
