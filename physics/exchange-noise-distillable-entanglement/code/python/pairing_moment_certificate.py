"""Integer upper bounds on the conditional-pairing Rains cost, for all t."""
from fractions import Fraction
from math import isqrt
import json
from pathlib import Path
import time

import numpy as np

from pairing_moment_checks import chain_data, pairing_characters


WEIGHT_SCALE = 1 << 34
KERNEL_SCALE = 1 << 20
ROOT_SCALE = 1 << 32
MAX_EVENTS = 1800


def integer_envelope(k):
    lookup, chars, relative, _ = pairing_characters(k)
    dims = chars[0]
    q_num = (k + 1 - 2*np.arange(len(dims))) * dims
    spin_dims = k + 1 - 2*np.arange(len(dims))
    roots = [isqrt(ROOT_SCALE**2 * int(n) // (1 << k)) for n in q_num]
    trace_mean = int(spin_dims @ q_num) << (6-k)
    spin_sum = sum(int(d)*(r+1) for d,r in zip(spin_dims, roots))
    if k == 0:
        return lookup, np.array([[KERNEL_SCALE]], dtype=np.int64), trace_mean, ROOT_SCALE
    scaled = []
    for row in chars:
        estimate = sum(int(c)*r for c, r in zip(row, roots))
        outward = abs(estimate) + sum(map(abs, map(int, row)))
        upper = (KERNEL_SCALE*outward**2 + ROOT_SCALE**2-1)//ROOT_SCALE**2
        scaled.append(upper)
    envelope = np.array(scaled, dtype=np.int64)[relative]
    assert np.array_equal(envelope, envelope.T)
    return lookup, envelope, trace_mean, spin_sum


def certify(L, data):
    start = time.perf_counter()
    initial, step, groups = chain_data(L, {k: x[0] for k, x in data.items()})
    size = len(initial)
    rate = 2*(L-1)
    maximum = max(int(np.max(data[k][1])) for k in groups)
    assert maximum*WEIGHT_SCALE < 2**63
    assert rate*WEIGHT_SCALE < 2**63
    W = np.zeros(size, dtype=np.int64)
    W[initial > 0] = WEIGHT_SCALE
    assert W.sum() == WEIGHT_SCALE
    den = WEIGHT_SCALE*KERNEL_SCALE
    rows = []
    negativity = []
    max_spin_ratio = max(Fraction(64*data[k][3],ROOT_SCALE*data[k][2]) for k in groups)
    norm_loss = max(data[k][3]*(1+isqrt(int(np.max(data[k][1]))//KERNEL_SCALE))
                    for k in groups)
    for k in range(MAX_EVENTS+1):
        missing = WEIGHT_SCALE-int(W.sum())
        assert 0 <= missing <= k*size
        dev = max(WEIGHT_SCALE-size*int(W.min()),
                  size*(int(W.max())+k)-WEIGHT_SCALE)
        if 16*dev <= WEIGHT_SCALE:
            tail = Fraction(1) + Fraction(dev**2, WEIGHT_SCALE*(WEIGHT_SCALE-dev))
            tail_negativity = Fraction(dev, WEIGHT_SCALE-dev)*max_spin_ratio
            break
        total = maximum*missing
        delta = norm_loss*missing
        baseline = 0
        for split, group in groups.items():
            _, envelope, trace_mean, spin_sum = data[split]
            weights = W[group]
            gram = weights @ envelope
            masses = weights.sum(axis=1)
            baseline += trace_mean*int(masses.sum())
            for w, gw, mass in zip(weights, gram, masses):
                if mass:
                    num = sum(int(u)*int(v) for u,v in zip(w,gw))
                    total += (num+int(mass)-1)//int(mass)
                    excess = num-KERNEL_SCALE*int(mass)**2
                    assert excess >= 0
                    if excess:
                        delta += spin_sum*(1+isqrt((excess-1)//KERNEL_SCALE))
        rows.append(total)
        negativity.append(Fraction(64*delta,ROOT_SCALE*baseline))
        W = ((L-1)*W+W[step].sum(axis=0))//rate
    else:
        raise RuntimeError(f"No tail within the fixed event budget for L={L}")
    max_num = max(rows)
    bound = max(Fraction(max_num, den), tail)
    neg_bound = max(max(negativity), tail_negativity)
    return dict(L=L, matchings=size, class_counts={i:len(g) for i,g in groups.items()},
                weight_scale=WEIGHT_SCALE, kernel_scale=KERNEL_SCALE,
                root_scale=ROOT_SCALE, residual_maximum_integer=maximum,
                certified_events=len(rows), event_bound_numerators=rows,
                event_bound_denominator=den, maximum_event=rows.index(max_num),
                tail_event=k, tail_relative_deviation_numerator=dev,
                tail_relative_deviation_denominator=WEIGHT_SCALE,
                tail_F_upper=str(tail), F_upper=str(bound),
                F_upper_decimal=float(bound),
                negativity_ratio_tail=str(tail_negativity),
                negativity_ratio_upper=str(neg_bound),
                negativity_ratio_upper_decimal=float(neg_bound),
                negativity_maximum_event=negativity.index(max(negativity)),
                negativity_event_upper=[str(x) for x in negativity],
                seconds=time.perf_counter()-start)


if __name__ == "__main__":
    data = {k: integer_envelope(k) for k in [0,2,4,6]}
    results = [certify(L, data) for L in [8,12]]
    root = Path(__file__).resolve().parents[1] / "results"
    target = root / "pairing_moment_exact_2026-11-05.json"
    target.write_text(json.dumps(results, indent=2)+"\n", encoding="utf-8")
    for row in results:
        print({k:v for k,v in row.items() if k not in
               {"event_bound_numerators","negativity_event_upper"}})
