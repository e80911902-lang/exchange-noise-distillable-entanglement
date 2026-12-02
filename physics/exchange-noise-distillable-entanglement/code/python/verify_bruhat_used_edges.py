"""Check used order comparisons directly, plus label->site physical convention."""
from singlet_dynamics import *
from fractions import Fraction
from half_swap_words import canonical
import gzip

def main():
    with gzip.open(ROOT/'results/bruhat_witness_certificate.json.gz','rt',encoding='utf8') as f:old=json.load(f)
    perms=old['permutations'];n=len(perms);checked=set();counts=dict(physical_nearest=0,origin_labels_adjacent=0,neither_adjacent=0)
    with gzip.open(ROOT/'results/bruhat_matrix_sparse_certificates.jsonl.gz','rt',encoding='utf8') as f:
        header=json.loads(next(f));lookup={canonical(r['matching']):r for r in header['matching_categories']}
        for line in f:
            c=json.loads(line)
            for a,b,value in zip(c['flow_rows'],c['flow_columns'],c['flow_data']):
                if value<=0 or a>=n or b>=n or (a,b) in checked:continue
                hi,lo=perms[a],perms[b];diff=[i for i in range(8) if hi[i]!=lo[i]]
                assert len(diff)==2;i,j=diff
                assert hi[i]==lo[j] and hi[j]==lo[i] and hi[i]>hi[j]
                assert not any(hi[j]<hi[k]<hi[i] for k in range(i+1,j))
                checked.add((a,b))
                physical=abs(hi[i]-hi[j])==1;origin=j-i==1
                counts['physical_nearest']+=physical;counts['origin_labels_adjacent']+=origin
                counts['neither_adjacent']+=not physical and not origin
    # An independent rank/prefix criterion finds the 56-element principal ideal.
    target=[0,4,1,5,2,6,3,7];arr=np.array(perms,dtype=np.int64);inside=np.ones(n,dtype=bool)
    for k in range(1,9):inside &= np.all(np.sort(arr[:,:k],axis=1)<=np.sort(target[:k]),axis=1)
    members=np.flatnonzero(inside);assert len(members)==56
    total=np.zeros((4,4),dtype=np.int64)
    for i in members:
        g=perms[i];M=canonical([(g[k],g[k+1]) for k in range(0,8,2)])
        total+=np.array(lookup[M]['integer_congruence_pt'],dtype=np.int64)
    w=np.array([0,1,-1,0]);value=Fraction(int(w@total@w),1536);assert value==Fraction(23,4)
    result=dict(date='2026-11-04',all_used_internal_positive_flow_arcs_are_downward_strong_bruhat_covers=True,
        unique_used_arcs=len(checked),used_arc_types=counts,physical_convention='g maps original label to final site; matching gM0',
        independent_principal_ideal_size=56,principal_ideal_witness_sum=str(value),
        scope='No claim that a purely nearest-neighbor order-flow proof is impossible; this checks the saved certificate.')
    (ROOT/'results/bruhat_used_edges_verification.json').write_text(json.dumps(result,indent=2),encoding='utf8')
    print(json.dumps(result,indent=2))

if __name__=='__main__':main()
