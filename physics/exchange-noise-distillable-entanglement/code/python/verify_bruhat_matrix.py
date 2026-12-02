"""Independently verify the saved 48 feasible flows; no optimizer is called.

Streams the initial verbose JSON and writes equivalent sparse JSONL evidence.
The mathematical reduction/classification is also checked in a separate
Wolfram physical-space calculation.
"""
from singlet_dynamics import *
from half_swap_words import canonical
from itertools import product
import gzip,hashlib

def streamed(path):
    decoder=json.JSONDecoder()
    with gzip.open(path,'rt',encoding='utf8') as f:
        buffer=f.read(1<<20)
        while '"certificates":' not in buffer:
            more=f.read(1<<20);assert more;buffer+=more
        start=buffer.index('[',buffer.index('"certificates":'))
        header=json.loads(buffer[:start]+'[]}')
        yield 'header',header
        buffer=buffer[start+1:]
        while True:
            buffer=buffer.lstrip(' \n\r\t,')
            if not buffer:
                more=f.read(1<<20);assert more;buffer+=more;continue
            if buffer[0]==']':
                tail=json.loads('{"certificates":[]'+buffer[1:]+f.read())
                assert tail.get('failed_cases',[])==[]
                break
            while True:
                try:
                    item,end=decoder.raw_decode(buffer);break
                except json.JSONDecodeError:
                    more=f.read(1<<20);assert more;buffer+=more
            yield 'certificate',item
            buffer=buffer[end:]

def main():
    start=time.perf_counter()
    with gzip.open(ROOT/'results/bruhat_witness_certificate.json.gz','rt',encoding='utf8') as f:prior=json.load(f)
    n=len(prior['permutations']);assert n==40320
    count=prior['summary']['covers'];assert count==341136
    rr0=np.array(prior['capacity_rows'][:count]);cc0=np.array(prior['capacity_columns'][:count])
    source=n;sink=n+1;seen_cases=set();outcomes=[]
    output_path=ROOT/'results/bruhat_matrix_sparse_certificates.jsonl.gz'
    with gzip.open(output_path,'wt',encoding='utf8',compresslevel=1) as output:
        for kind,data in streamed(ROOT/'results/bruhat_matrix_flow_certificates.json.gz'):
            if kind=='header':
                lookup={canonical(r['matching']):r for r in data['matching_categories']}
                assert len(lookup)==105
                cats=[lookup[canonical([(g[i],g[i+1]) for i in range(0,8,2)])] for g in prior['permutations']]
                output.write(json.dumps(data)+'\n');continue
            rec=data['case'];s,a,b,i,j=[rec[k] for k in ['sector','a','b','i','j']]
            case=(s,a,b,i,j);assert case not in seen_cases;seen_cases.add(case)
            weights=[]
            for cat in cats:
                if cat['K']==4:
                    v=int(cat['direction']==a)-int(cat['direction']==b) if cat['sector']==s else -1
                else:v=-(4 if cat['K']==0 else 1) if cat['local_labels']==[i,j] else 0
                weights.append(v)
            weights=np.array(weights,dtype=np.int64);inf=int(abs(weights).sum())+1
            pos=np.flatnonzero(weights>0);neg=np.flatnonzero(weights<0)
            rr=np.concatenate([rr0,np.full(len(pos),source),neg]);cc=np.concatenate([cc0,pos,np.full(len(neg),sink)])
            caps=np.concatenate([np.full(count,inf),weights[pos],-weights[neg]])
            cap=sparse.csr_matrix((caps,(rr,cc)),shape=(n+2,n+2))
            flow=sparse.csr_matrix((data['flow_data'],(data['flow_rows'],data['flow_columns'])),shape=(n+2,n+2))
            assert (flow+flow.T).nnz==0 and np.all((cap-flow).data>=0)
            sums=np.asarray(flow.sum(axis=1)).ravel();value=int(weights[pos].sum())
            assert np.all(sums[:n]==0) and int(sums[source])==value and int(sums[sink])==-value
            assert value==rec['flow_value']==1536 and rec['maximum_integer_value']==0
            selected=set(data['selected_nodes']);assert source in selected and sink not in selected
            assert all(int(x) not in selected or int(y) in selected for x,y in zip(rr0,cc0))
            assert sum(int(w) for x,w in enumerate(weights) if x in selected)==0
            flow.eliminate_zeros();coo=flow.tocoo()
            data.update(flow_rows=coo.row.tolist(),flow_columns=coo.col.tolist(),flow_data=coo.data.tolist())
            output.write(json.dumps(data)+'\n')
            outcomes.append(dict(case=case,flow=value,verified_without_optimization=True))
            if len(outcomes)%12==0:print('independent flow certificates checked',len(outcomes),flush=True)
    expected={(s,a,b,i,j) for s,a,b,i,j in product(range(2),range(3),range(3),range(2),range(2)) if a!=b}
    assert seen_cases==expected
    result=dict(date='2026-11-04',all_48_certificates_verified=True,optimizer_called=False,
        source_capacity_equals_feasible_flow=1536,group_size=n,covers=count,
        sparse_certificate_file=output_path.name,sparse_certificate_sha256=hashlib.sha256(output_path.read_bytes()).hexdigest(),
        scope='Certifies the finite-group inequalities, hence full L8 j0 block under the proved matrix reduction. Not all L or j1.',
        elapsed_seconds=time.perf_counter()-start,details=outcomes)
    (ROOT/'results/bruhat_matrix_independent_verification.json').write_text(json.dumps(result,indent=2),encoding='utf8')
    print(json.dumps({k:v for k,v in result.items() if k!='details'},indent=2))

if __name__=='__main__':main()
