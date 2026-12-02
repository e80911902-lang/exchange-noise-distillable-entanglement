"""All-time full-state bounds from a classwise maximum of covering weights.

The integer upper envelope is evaluated for all single cuts of open chains
through N=14. Each continuous-time law is a Poisson mixture of the powers.
"""
from collections import defaultdict
from math import factorial
from pathlib import Path
import json

import numpy as np

from half_swap_words import matchings, transformed


SCALE = 1 << 47
EVENT_BUDGET = 4000


def partition(coverings, cut):
    by_internal = defaultdict(list)
    for i, covering in enumerate(coverings):
        internal = tuple((x, y) for x, y in covering if x >= cut or y < cut)
        by_internal[internal].append(i)
    by_size = defaultdict(list)
    for internal, indices in by_internal.items():
        k = cut - 2 * sum(y < cut for _, y in internal)
        assert len(indices) == factorial(k)
        by_size[len(indices)].append(indices)
    return {size: np.array(groups, dtype=np.int32) for size, groups in by_size.items()}


def certificate(n):
    coverings = list(matchings(list(range(n))))
    count = len(coverings)
    index = {m: i for i, m in enumerate(coverings)}
    swaps = np.array([[index[transformed(m, b)] for m in coverings]
                      for b in range(n-1)], dtype=np.int32)
    identity = np.arange(count)
    assert all(np.array_equal(s[s], identity) for s in swaps)
    cuts = range(1, n//2+1)  # reflection fixes the dimer input
    groups = [partition(coverings, cut) for cut in cuts]
    del index, coverings
    weights = np.zeros(count, dtype=np.int64)
    dimers = tuple((i, i+1) for i in range(0, n, 2))
    # The generator of matchings lists this covering first. Verify the order.
    assert next(matchings(list(range(n)))) == dimers
    weights[0] = SCALE
    assert max(2*(n-1), factorial(n//2)) * SCALE < 2**63
    peak = [0]*len(cuts)
    at_peak = [0]*len(cuts)
    for event in range(EVENT_BUDGET+1):
        tail = count * (int(weights.max()) + event)
        if 64 * tail <= 65 * SCALE:
            break
        for i, by_size in enumerate(groups):
            raw = 0
            for size, ids in by_size.items():
                selected = weights[ids]
                maxima = selected[:, 0] if size == 1 else selected.max(axis=1)
                raw += size * int(maxima.sum())
            upper = raw + count * event
            if upper > peak[i]:
                peak[i], at_peak[i] = upper, event
        weights = ((n-1)*weights + weights[swaps].sum(axis=0)) // (2*(n-1))
    else:
        raise RuntimeError(f"Tail cutoff not reached for N={n}")
    # For cuts with no pairing uncertainty the exact supremum is one.
    bounds = []
    for cut, by_size, value, where in zip(cuts, groups, peak, at_peak):
        final = SCALE if max(by_size) == 1 else max(value, tail)
        bounds.append({"cut": cut, "peak_finite_numerator": value, "peak_event": where,
                       "all_time_numerator": final})
    return {"N": n, "coverings": count, "tail_event": event, "tail_numerator": tail,
            "bounds_by_cut": bounds}


if __name__ == "__main__":
    records = []
    for length in range(2, 15, 2):
        record = certificate(length)
        records.append(record)
        largest = max(b["all_time_numerator"] for b in record["bounds_by_cut"])
        print(f"N={length}, tail after {record['tail_event']}, max upper={largest/SCALE:.9f}",
              flush=True)
    output = {"weight_denominator": SCALE, "tail_threshold_ratio": "65/64",
              "normalization": "P=(I+sum_b T_b/(N-1))/2", "records": records}
    (Path(__file__).resolve().parents[1] / "results" / "full_pairing_checks.json").write_text(
        json.dumps(output, indent=2) + "\n", encoding="utf-8")
