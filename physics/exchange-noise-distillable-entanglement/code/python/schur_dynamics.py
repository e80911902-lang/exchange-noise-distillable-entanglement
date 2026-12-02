"""Singlet-space evolution, with independent coupled-Schur negativity evaluation."""
from singlet_dynamics import *
from scipy.sparse.linalg import LinearOperator

def dyck_paths(L):
    paths=[]
    def rec(p,h):
        if len(p)==L:
            if h==0:paths.append(p)
            return
        if h<L-len(p):rec(p+[1],h+1)
        if h>0:rec(p+[-1],h-1)
    rec([],0);return paths

def young_basis(L,basis):
    paths=dyck_paths(L);U=np.zeros((len(basis),len(paths)))
    for k,path in enumerate(paths):
        for row,x in enumerate(basis):
            amp=1.;spin=0.;mag=0.
            for i,step in enumerate(path):
                up=((x>>(L-1-i))&1)==1
                if step==1:
                    c=(spin+mag+1) if up else (spin-mag+1)
                    amp*=np.sqrt(max(0.,c)/(2*spin+1))
                else:
                    c=(spin-mag) if up else (spin+mag)
                    amp*=(-1 if up else 1)*np.sqrt(max(0.,c)/(2*spin+1))
                spin+=step/2;mag+=(.5 if up else -.5)
                if abs(amp)<1e-16:break
            U[row,k]=amp
    assert np.linalg.norm(U.T@U-np.eye(len(paths)))<1e-10
    return paths,U

def half_multiplets(n):
    half=2**n;minus=np.zeros((half,half))
    for x in range(half):
        for i in range(n):
            if (x>>i)&1:minus[x^(1<<i),x]=1
    result={}
    for j in range(n//2+1):
        basis=[x for x in range(half) if x.bit_count()==n//2+j]
        vals,v=np.linalg.eigh(total_spin_squared(n,basis))
        hw=np.zeros((half,sum(abs(vals-j*(j+1))<1e-8)))
        hw[basis,:]=v[:,abs(vals-j*(j+1))<1e-8]
        vectors={j:hw}
        for m in range(j,-j,-1):vectors[m-1]=minus@vectors[m]/np.sqrt((j+m)*(j-m+1))
        result[j]=vectors
    return result

def setup_schur(L):
    n=L//2;basis=[x for x in range(2**L) if x.bit_count()==n];idx={x:i for i,x in enumerate(basis)}
    paths,U=young_basis(L,basis);d=len(paths);generators=[]
    for i in range(L-1):
        perm=[idx[flip(x,i,i+1)] for x in basis]
        p=U.T@U[perm,:];p[abs(p)<1e-12]=0
        assert np.linalg.norm(p@p-np.eye(d))<1e-10
        generators.append(sparse.csr_matrix(p))
    multiplets=half_multiplets(n);cols=[];blocks={};offset=0
    for j,vec in multiplets.items():
        m=vec[j].shape[1];start=offset
        for alpha in range(m):
            for beta in range(m):
                vector=sum((-1.)**(j-z)*np.kron(vec[z][:,alpha],vec[-z][:,beta]) for z in range(-j,j+1))/np.sqrt(2*j+1)
                cols.append(vector[basis]);offset+=1
        blocks[j]=(start,offset,m)
    C=np.stack(cols,axis=1);R=U.T@C
    assert np.linalg.norm(R.T@R-np.eye(d))<1e-10
    init=paths.index([1,-1]*n)
    return d,generators,R,blocks,init

def diagnostics(rho,R,blocks):
    x=R.T@rho@R;norm=0.;pinched=0.;bound=0.;minpt=[];pj=[]
    for j,(a,b,m) in blocks.items():
        weight=float(np.trace(x[a:b,a:b]));pj.append(weight);bound+=(2*j+1)*weight
        for k,(c,d,n) in blocks.items():
            if k<j:continue
            pt=x[a:b,c:d].reshape(m,m,n,n).transpose(0,3,2,1).reshape(m*n,m*n)
            if j==k:
                ev=np.linalg.eigvalsh((pt+pt.T)/2);v=(2*j+1)*abs(ev).sum();pinched+=v;norm+=v
                minpt.append(dict(j=j,min_eigenvalue_unnormalized=float(min(ev)),weight=weight))
            else:norm+=2*np.sqrt((2*j+1)*(2*k+1))*np.linalg.svd(pt,compute_uv=False).sum()
    return dict(logneg=float(np.log(norm)),pinched_logneg=float(np.log(pinched)),spin_bound=float(np.log(bound)),
                multiplicity_excess=float(np.log(pinched/bound)),spin_probabilities=pj,partial_transpose_blocks=minpt)

def run_case(L,rates,times,label):
    begin=time.perf_counter();d,ps,R,blocks,init=setup_schur(L)
    total=sum(rates)
    def action(v):
        rho=np.asarray(v).reshape(d,d);out=-total*rho
        for rate,p in zip(rates,ps):out+=rate*(p@(p@rho).T).T
        return out.ravel()
    G=LinearOperator((d*d,d*d),matvec=action,rmatvec=action,dtype=float)
    traceG=sum(rate*(p.diagonal().sum()**2-d*d) for rate,p in zip(rates,ps))
    rho=np.zeros(d*d);rho[init*d+init]=1;last=0.;rows=[]
    for t in times:
        if t>last:rho=expm_multiply((t-last)*G,rho,traceA=(t-last)*traceG)
        mat=rho.reshape(d,d);row=diagnostics(mat,R,blocks);row['t']=t
        row['trace_error']=float(abs(np.trace(mat)-1));row['min_eigenvalue']=float(np.linalg.eigvalsh(mat)[0])
        assert row['trace_error']<1e-9 and row['min_eigenvalue']>-1e-10
        rows.append(row);last=t
    return dict(L=L,label=label,rates=rates,singlet_dimension=d,elapsed_seconds=time.perf_counter()-begin,rows=rows)

if __name__=='__main__':
    baseline=json.loads((ROOT/'results/singlet_dynamics.json').read_text())['cases'][1]
    times=[.2,.5,1.,2.,4.,8.]
    out=dict(scope='one L12 holdout and two predefined L8 rate counterexample checks; no exponent fit',cases=[])
    for L,rates,label in [(8,[1.]*7,'uniform_validation'),(12,[1.]*11,'uniform_holdout'),
                          (8,[.1,3.,.2,1.,2.,.3,4.],'asymmetric_rates'),
                          (8,[4.,.1,4.,.1,4.,.1,4.],'alternating_rates')]:
        case=run_case(L,rates,times,label);out['cases'].append(case)
        if label=='uniform_validation':
            for r in case['rows']:
                ref=next(x for x in baseline['times'] if x['t']==r['t'])
                for key in ['logneg','pinched_logneg','spin_bound']:assert abs(r[key]-ref[key])<1e-10
        print(L,label,'seconds',case['elapsed_seconds'],flush=True)
        for row in case['rows']:print(row['t'],row['logneg'],row['multiplicity_excess'],min(x['min_eigenvalue_unnormalized'] for x in row['partial_transpose_blocks']),flush=True)
        (ROOT/'results/schur_dynamics.json').write_text(json.dumps(out,indent=2),encoding='utf8')
