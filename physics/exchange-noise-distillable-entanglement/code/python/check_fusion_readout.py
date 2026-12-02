"""Resolve all successive local spins except the cut spin, which stays coherent."""
import os
for key in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[key] = "1"

from collections import defaultdict
from itertools import accumulate
from pathlib import Path
import json

RESULTS = Path(__file__).resolve().parents[1] / "results"
import numpy as np
import scipy
from check_cut_information import dyck_paths, entropy, evolve
from check_four_blocks import shannon


def readout(rho, heights, cut, original_entropy):
    branches, sectors = defaultdict(list), defaultdict(list)
    for i, path in enumerate(heights):
        left, j2, right = path[:cut-1], path[cut-1], path[cut:]
        branches[(left,right)].append(i)
        sectors[j2].append((left,right,i))
    diagonal = rho.diagonal()
    gain = 0.
    for indices in branches.values():
        assert len(indices)<=2
        if len(indices)==2:
            gain += shannon(diagonal[indices])-entropy(rho[np.ix_(indices,indices)])
    yield_spin = pinched_entropy = loss_a = loss_b = loss_both = 0.
    for j2, entries in sectors.items():
        left, right, indices = zip(*sorted(entries))
        d_a, d_b = len(set(left)), len(set(right))
        assert d_a*d_b==len(indices)
        block = rho[np.ix_(indices,indices)]
        weight = np.trace(block)
        if weight<1e-14:
            continue
        pinched_entropy += entropy(block)
        yield_spin += weight*np.log(1+j2)
        norm = (block/weight).reshape(d_a,d_b,d_a,d_b)
        ma = np.trace(norm, axis1=1, axis2=3)
        mb = np.trace(norm, axis1=0, axis2=2)
        sa, sb, sab = entropy(ma), entropy(mb), entropy(block/weight)
        q = (block.diagonal()/weight).reshape(d_a,d_b)
        pa, pb = q.sum(axis=1), q.sum(axis=0)
        # CMI lost on Alice when her path is made classical while Bob stays quantum.
        conditional_b = sum(entropy(norm[i,:,i,:]) for i in range(d_a))-shannon(pa)
        conditional_a = sum(entropy(norm[:,i,:,i]) for i in range(d_b))-shannon(pb)
        loss_a += weight*(sa-sab+conditional_b)
        loss_b += weight*(sb-sab+conditional_a)
        classical = shannon(pa)+shannon(pb)-shannon(q.ravel())
        loss_both += weight*(sa+sb-sab-classical)
    coherence = pinched_entropy-original_entropy
    excess = coherence+min(loss_a,loss_b)
    assert min(gain,loss_a,loss_b, loss_both-max(loss_a,loss_b),
               coherence-gain,excess-gain)>-1e-9
    return dict(B_D=yield_spin,distilled_excess=gain,spin_coherence=coherence,
                quantum_bob_loss=loss_a,quantum_alice_loss=loss_b,
                both_readouts_excess_upper=coherence+loss_both,
                full_excess_upper=excess,width=excess-gain)


if __name__=="__main__":
    direct = json.loads((RESULTS / "four_block_checks.json").read_text())["physical"]
    rows, checks = [], []
    times = [.25,1.,4.]
    for n in (4,6,8,10,12,14,16):
        paths = list(map(tuple,dyck_paths(n)))
        heights = [tuple(accumulate(p)) for p in paths]
        cuts = (n//2-1,n//2) if n==16 else range(1,n)
        for s,rho in zip(times,evolve(paths,times)):
            sae = entropy(rho)
            for cut in cuts:
                row = readout(rho,heights,cut,sae)
                rows.append(dict(N=n,cut=cut,s=s,**row))
                for p in direct:
                    if (p["N"],p["cut"],p["offset"],p["s"])!=(n,cut,1,s):
                        continue
                    error = max(abs(row["B_D"]-p["B_D"]),
                                p["group_gain"]-row["distilled_excess"],
                                row["B_D"]+row["both_readouts_excess_upper"]-p["unread_upper"],0.)
                    assert error<1e-9
                    checks.append(error)
        print(n,flush=True)
    result = dict(numpy=np.__version__,scipy=scipy.__version__,physical_overlap=len(checks),
                  max_overlap_discrepancy=max(checks),rows=rows)
    (RESULTS / "fusion_readout.json").write_text(json.dumps(result,indent=2)+"\n",encoding="utf-8")
    print(rows[-1])
