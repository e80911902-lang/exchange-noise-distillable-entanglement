"""L8 j1: exact integer physical projection and a predetermined matrix criterion.

Stops at the first failed sufficient scalar condition, and distinguishes it
from an actual PT counterexample. No physical parameter/size scan.
"""
from bruhat_witness import *
from half_swap_words import matchings,canonical
from itertools import product

def classify_j1():
    H=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],dtype=np.int64)
    U=np.zeros((16,3),dtype=np.int64)
    for i in range(4):U[15^(1<<(3-i))]=H[i]
    assert np.array_equal(U.T@U,4*np.eye(3,dtype=np.int64))
    minus=np.zeros((16,16),dtype=np.int64)
    for x in range(16):
        for i in range(4):
            if (x>>i)&1:minus[x^(1<<i),x]+=1
    us=[U,minus@U,minus@minus@U]
    B=np.stack([sum((-1)**k*np.kron(us[k][:,a],us[2-k][:,b]) for k in range(3)) for a,b in product(range(3),repeat=2)],axis=1)
    assert np.array_equal(B.T@B,192*np.eye(9,dtype=np.int64))
    roots={e:(H[e[0]]-H[e[1]])//2 for e in combinations(range(4),2)}
    starsA=[(0,1),(0,2),(0,3)];starsB=[(0,3),(1,3),(2,3)]
    fa=sum(np.outer(roots[e],roots[e]) for e in starsA)
    fb=sum(np.outer(roots[e],roots[e]) for e in starsB)
    for frame in [fa,fb]:
        v=(frame-np.eye(3,dtype=np.int64))[0]
        assert np.array_equal(frame,np.eye(3,dtype=np.int64)+np.outer(v,v))
    rows=[]
    for M in matchings(list(range(8))):
        R=B.T@unnormalized_matching(M)
        X=np.outer(R,R).reshape(3,3,3,3).transpose(0,3,2,1).reshape(9,9)
        assert np.all(X%576==0);X=X//576
        K=sum((a<4)!=(b<4) for a,b in M)
        rec=dict(matching=M,K=K,integer_pt_factor_3over16=X.tolist())
        if K==0:assert not np.any(X)
        elif K==2:
            e=next((a,b) for a,b in M if b<4)
            f=next((a-4,b-4) for a,b in M if a>=4)
            root=np.kron(roots[e],roots[f]);assert np.array_equal(X,np.outer(root,root))
            rec.update(A_internal=e,B_internal=f)
        else:
            assert np.array_equal(X,X.T) and np.array_equal(X@X,np.eye(9,dtype=np.int64))
            assert np.all(np.sum(abs(X),axis=1)==1) and np.trace(X)==3
            assert sorted(np.diag(X).tolist())==[0]*6+[1]*3
        rows.append(rec)
    off=[sorted({c for rec in rows if rec['K']==4 for c in range(9) if c!=r and rec['integer_pt_factor_3over16'][r][c]!=0}) for r in range(9)]
    assert all(len(c)==4 for c in off)
    return rows,dict(local_integer_highest_weight=U.tolist(),global_integer_basis_gram_factor=192,
        projected_pt_common_factor='3/16',starA=starsA,starB=starsB,frameA=fa.tolist(),frameB=fb.tolist(),
        off_targets=off,all_105_physical_classifications_exact=True)

def main():
    start=time.perf_counter();raw,algebra=classify_j1();lookup={r['matching']:r for r in raw}
    with gzip.open(ROOT/'results/bruhat_witness_certificate.json.gz','rt',encoding='utf8') as f:old=json.load(f)
    perms=old['permutations'];n=len(perms);source=n;sink=n+1;count=old['summary']['covers']
    dr=np.array(old['capacity_rows'][:count],dtype=np.int32);dc=np.array(old['capacity_columns'][:count],dtype=np.int32)
    cats=[lookup[canonical([(g[i],g[i+1]) for i in range(0,8,2)])] for g in perms]
    k4=np.array([c['K']==4 for c in cats]);k2=np.array([c['K']==2 for c in cats])
    matrices=np.array([c['integer_pt_factor_3over16'] for c in cats],dtype=np.int64)
    results=[];failed=[];stop=False
    with gzip.open(ROOT/'results/bruhat_j1_flow_certificates.jsonl.gz','wt',encoding='utf8',compresslevel=1) as outcert:
        outcert.write(json.dumps(dict(algebra=algebra,matching_categories=raw))+'\n')
        for r in range(9):
            offs=algebra['off_targets'][r]
            for signs in product([-1,1],repeat=len(offs)):
                k4weights=-(matrices[:,r,r]+sum(s*matrices[:,r,c] for s,c in zip(signs,offs)))
                for e,f in product(algebra['starA'],algebra['starB']):
                    budget=np.array([c['K']==2 and c['A_internal']==tuple(e) and c['B_internal']==tuple(f) for c in cats],dtype=np.int64)
                    weights=k4weights*k4-budget
                    inf=int(np.abs(weights).sum())+1;pos=np.flatnonzero(weights>0);neg=np.flatnonzero(weights<0)
                    rr=np.concatenate([dr,np.full(len(pos),source,dtype=np.int32),neg]);cc=np.concatenate([dc,pos,np.full(len(neg),sink,dtype=np.int32)])
                    data=np.concatenate([np.full(count,inf,dtype=np.int64),weights[pos],-weights[neg]])
                    cap=sparse.csr_matrix((data,(rr,cc)),shape=(n+2,n+2));flow=maximum_flow(cap,source,sink,method='dinic')
                    value=int(weights[pos].sum()-flow.flow_value)
                    assert (flow.flow+flow.flow.T).nnz==0 and np.all((cap-flow.flow).data>=0)
                    totals=np.asarray(flow.flow.sum(axis=1)).ravel();assert np.all(totals[:n]==0)
                    assert int(totals[source])==int(flow.flow_value) and int(totals[sink])==-int(flow.flow_value)
                    rec=dict(row=r,signs=signs,A_internal=e,B_internal=f,maximum_integer_value=value,flow_value=int(flow.flow_value))
                    results.append(rec)
                    fl=flow.flow.copy();fl.eliminate_zeros();coo=fl.tocoo()
                    outcert.write(json.dumps(dict(case=rec,flow_rows=coo.row.tolist(),flow_columns=coo.col.tolist(),flow_data=coo.data.tolist()))+'\n')
                    if value>0:
                        residual=(cap-flow.flow).tocsr();seen={source};todo=deque([source])
                        while todo:
                            x=todo.popleft()
                            for j in range(residual.indptr[x],residual.indptr[x+1]):
                                y=int(residual.indices[j])
                                if residual.data[j]>0 and y not in seen:seen.add(y);todo.append(y)
                        ideal=sorted(i for i in seen if i<n)
                        assert sum(int(weights[i]) for i in ideal)==value
                        assert all(int(x) not in seen or int(y) in seen for x,y in zip(dr,dc))
                        X=matrices[ideal].sum(axis=0);ev,vec=np.linalg.eigh(X.astype(float))
                        rec.update(ideal_size=len(ideal),actual_min_pt_eigenvalue_before_factor=float(ev[0]))
                        if ev[0]<-1e-8:
                            w=np.rint(vec[:,0]*100000).astype(np.int64)
                            ex=int(w.astype(object)@X.astype(object)@w.astype(object));assert ex<0
                            rec.update(strict_negative_integer_witness=w.tolist(),integer_expectation=ex)
                        failed.append(dict(case=rec,ideal_indices=ideal,integer_pt_factor_3over16=X.tolist()))
                        stop=True;break
                    if len(results)%108==0:print('completed',len(results),'of1296','seconds',time.perf_counter()-start,flush=True)
                    if time.perf_counter()-start>180:stop=True;break
                if stop:break
            if stop:break
    out=dict(date='2026-11-04',scope='L8 j1 only; all 1296 sufficient conditions required for the full-block theorem.',
        algebra=algebra,completed_problems=len(results),all_1296_passed=len(results)==1296 and not failed,
        stopped_on_failed_sufficient_bound=bool(failed),actual_matrix_counterexample=any('strict_negative_integer_witness' in x['case'] for x in failed),
        elapsed_seconds=time.perf_counter()-start,problems=results)
    (ROOT/'results/bruhat_j1_summary.json').write_text(json.dumps(out,indent=2),encoding='utf8')
    (ROOT/'results/bruhat_j1_failed_cases.json').write_text(json.dumps(failed,indent=2),encoding='utf8')
    print(json.dumps({k:v for k,v in out.items() if k not in ['algebra','problems']},indent=2))

if __name__=='__main__':main()
