"""Exact Taylor + LDL certificates at an existing small-time PPT check.

No new physical model or extrapolation. Integer TL representation is verified
against all physical swaps before use. Fractions appear only in certificates.
"""
from singlet_dynamics import *
from fractions import Fraction
from math import factorial,ceil
import gzip
import sys

# Exact determinant ratios can exceed Python's default decimal-output limit.
sys.set_int_max_str_digits(0)

ORDER=160
T=Fraction(1,5)

def link_patterns(n,end=0):
    out=[]
    def rec(i,stack,pairs):
        if i==n:
            if len(stack)==end:out.append((tuple(sorted(pairs)),tuple(stack)))
            return
        if len(stack)<n-i+end:rec(i+1,stack+[i],pairs)
        if stack:rec(i+1,stack[:-1],pairs+[(stack[-1],i)])
    rec(0,[],[])
    return out

def vectors(n,patterns,basis):
    V=np.zeros((len(basis),len(patterns)),dtype=np.int64)
    for col,(pairs,defects) in enumerate(patterns):
        for row,x in enumerate(basis):
            if any(not ((x>>(n-1-i))&1) for i in defects):continue
            a=1
            for i,j in pairs:
                # Orient every noncrossing singlet from odd site to even site.
                if i%2:i,j=j,i
                ui=(x>>(n-1-i))&1;uj=(x>>(n-1-j))&1
                if ui==uj:a=0;break
                a*=1 if ui else -1
            V[row,col]=a
    return V

def tl_maps(n,patterns,V,basis):
    lookup={p[0]:i for i,p in enumerate(patterns)};maps=[];idx={x:i for i,x in enumerate(basis)}
    for i in range(n-1):
        dest=[];weights=[]
        for pairs,_ in patterns:
            partner={a:b for a,b in pairs}|{b:a for a,b in pairs}
            if partner[i]==i+1:dest.append(lookup[pairs]);weights.append(2)
            else:
                a,b=partner[i],partner[i+1]
                rest=[p for p in pairs if i not in p and i+1 not in p]
                new=tuple(sorted(rest+[tuple(sorted((i,i+1))),tuple(sorted((a,b)))]))
                dest.append(lookup[new]);weights.append(1)
        dest=np.array(dest);weights=np.array(weights)
        perm=np.array([idx[flip(x,n-1-i,n-2-i)] for x in basis])
        assert np.array_equal(V[perm,:],V-V[:,dest]*weights)
        maps.append((dest,weights))
    return maps

def G(C,maps):
    out=np.zeros_like(C)
    for dest,w in maps:
        TC=np.zeros_like(C);np.add.at(TC,dest,w[:,None]*C)
        TCT=np.zeros_like(C);np.add.at(TCT.T,dest,w[:,None]*TC.T)
        out+=TCT-TC-TC.T
    return out

def coupling_basis(n,j,physical_basis):
    patterns=link_patterns(n,2*j);half_basis=list(range(2**n))
    U=vectors(n,patterns,half_basis).astype(np.int64)
    minus=np.zeros((2**n,2**n),dtype=np.int64)
    for x in half_basis:
        for i in range(n):
            if (x>>i)&1:minus[x^(1<<i),x]+=1
    us=[U]
    for k in range(2*j):us.append(minus@us[-1])
    cols=[]
    for a in range(U.shape[1]):
        for b in range(U.shape[1]):
            col=sum((-1)**k*np.kron(us[k][:,a],us[2*j-k][:,b]) for k in range(2*j+1))
            cols.append(col[physical_basis])
    B=np.stack(cols,axis=1)
    return B,U.shape[1]

def ldl_certificate(A,den,error,deadline):
    n=len(A);W=[[int(v) for v in row] for row in A]
    prev=1;lower=[[0]*n for _ in range(n)];pivots=[];R=[];min_pair=None
    for k in range(n):
        if time.perf_counter()>deadline:return dict(status='budget_exhausted',completed_pivots=k)
        pivot=W[k][k]
        if pivot<=0:
            return dict(status='nonpositive_truncated_pivot',pivot_index=k,pivot=str(pivot),
                        note='Requires explicit witness before interpreting physical sign.')
        if min_pair is None or pivot*min_pair[1]<min_pair[0]*prev:min_pair=(pivot,prev)
        # Row bound for L^{-1}, using integer ceilings of each |L_ij|.
        row_bound=1
        for col in range(k):
            num,div=lower[k][col];row_bound+=((abs(num)+abs(div)-1)//abs(div))*R[col]
        R.append(row_bound)
        for i in range(k+1,n):lower[i][k]=(W[i][k],pivot)
        for i in range(k+1,n):
            for h in range(i,n):
                num=pivot*W[i][h]-W[i][k]*W[k][h]
                q,rem=divmod(num,prev);assert rem==0
                W[i][h]=q;W[h][i]=q
        pivots.append(pivot);prev=pivot
    bound=Fraction(min_pair[0],min_pair[1]*den*n*max(R)**2)
    return dict(status='certified_positive' if bound>error else 'positive_truncation_only',
                dimension=n,positive_pivots=n,lower_bound=str(bound),remainder_bound=str(error),
                lower_bound_float=float(bound),remainder_bound_float=float(error),
                certificate_margin_float=float(bound-error),max_inverse_row_sum_bound=str(max(R)))

def run_case(L,deadline):
    start=time.perf_counter();patterns=link_patterns(L);d=len(patterns)
    basis=[x for x in range(2**L) if x.bit_count()==L//2]
    V=vectors(L,patterns,basis);maps=tl_maps(L,patterns,V,basis)
    init=next(i for i,p in enumerate(patterns) if p[0]==tuple((a,a+1) for a in range(0,L,2)))
    derivative=np.zeros((d,d),dtype=object);derivative[init,init]=1
    den0=T.denominator**ORDER*factorial(ORDER)
    accum=den0*derivative.copy()
    for k in range(1,ORDER+1):
        derivative=G(derivative,maps)
        coefficient=den0//(T.denominator**k*factorial(k))
        accum+=coefficient*T.numerator**k*derivative
        if k%40==0:print('L',L,'exact series order',k,flush=True)
        if time.perf_counter()>deadline:return dict(L=L,status='budget_exhausted',series_order=k)
    den=den0*2**(L//2);out=[]
    x=2*(L-1)*T
    remainder=Fraction(3**ceil(x),1)*x**(ORDER+1)/factorial(ORDER+1)
    for j in [0,1]:
        B,m=coupling_basis(L//2,j,basis);R=B.T@V
        A=R.astype(object)@accum@R.T.astype(object)
        A=A.reshape(m,m,m,m).transpose(0,3,2,1).reshape(m*m,m*m)
        projection_norm_bound=int(np.sum(B*B))
        cert=ldl_certificate(A,den,projection_norm_bound*remainder,deadline)
        cert.update(j=j,multiplicity=m,projection_norm_squared_upper=projection_norm_bound)
        path=ROOT/f'results/exact_ppt_L{L}_j{j}_t1over5.json.gz'
        with gzip.open(path,'wt',encoding='utf8') as f:
            json.dump(dict(L=L,j=j,t=str(T),order=ORDER,common_denominator=str(den),
                integer_partial_transpose=[[str(v) for v in row] for row in A],certificate=cert),f)
        out.append(cert)
        print('L',L,'j',j,cert['status'],'seconds',time.perf_counter()-start,flush=True)
    return dict(L=L,singlet_dimension=d,physical_dimension=len(basis),certificates=out,
                elapsed_seconds=time.perf_counter()-start)

def main():
    start=time.perf_counter();deadline=start+180
    cases=[]
    for L in [8,12]:
        cases.append(run_case(L,deadline))
        if time.perf_counter()>deadline:break
    out=dict(date='2026-11-04',scope='Original open chain, adjacent dimers, fixed uniform rates, rigorous single-time signs only; not a general conjecture proof.',
        order=ORDER,t=str(T),budget_seconds=180,cases=cases,elapsed_seconds=time.perf_counter()-start)
    (ROOT/'results/exact_ppt_point_closeout.json').write_text(json.dumps(out,indent=2),encoding='utf8')
    print(json.dumps(dict(elapsed_seconds=out['elapsed_seconds'],
        cases=[dict(L=c['L'],certificates=[{k:a[k] for k in ['j','status','lower_bound_float','remainder_bound_float'] if k in a} for a in c.get('certificates',[])]) for c in cases]),indent=2))

if __name__=='__main__':main()
