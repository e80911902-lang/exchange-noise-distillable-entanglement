"""Compare spin-protocol and shared-record rates in the open-chain model."""

import json
from math import log, sqrt
from time import perf_counter

import numpy as np
import scipy
from scipy import sparse
from scipy.sparse.linalg import expm_multiply

from logarithmic_growth_checks import pair_generator
from manuscript_growth_figure import ROOT, exclusion_laws, spin_yield


TIMES = (1, 2, 4, 8, 16, 32, 64, 128, 256)
LENGTHS = (1, 2, 4, 8)
SEED = 2026110601
SAMPLES = 4096


def covering_sites(n, length):
    left = np.arange(0, n, 2 * length)[:, None] + np.arange(length)
    return left.ravel(), left.ravel() + length


def semigroup_scan(n):
    pairs, generator = pair_generator(n)
    left, right = np.asarray(pairs).T
    crossing = (left < n // 2) & (right >= n // 2)
    law = np.column_stack([
        (right - left == length) & (left % (2 * length) < length)
        for length in LENGTHS
    ]).astype(float)
    step = (np.arange(n) < n // 2).astype(float)
    one_body = sparse.diags(
        (np.ones(n - 1), -np.r_[1, 2 * np.ones(n - 2), 1], np.ones(n - 1)),
        offsets=(-1, 0, 1), format="csr",
    )
    previous = 0
    means, transport, minima = {}, {}, {}
    normalization_error = 0.0
    for t in TIMES:
        law = expm_multiply((t - previous) * generator, law)
        step = expm_multiply((t - previous) * one_body, step)
        previous = t
        assert np.min(law) >= -1e-12
        for column in law.T:
            mass = (np.bincount(left, weights=column, minlength=n)
                    + np.bincount(right, weights=column, minlength=n))
            normalization_error = max(normalization_error, float(np.max(abs(mass - 1))))
        means[t] = law[crossing].sum(axis=0).tolist()
        transport[t] = float(step @ (1 - step))
        for s in (2 * t, 4 * t):
            if s not in TIMES or s < 4:
                continue
            close = right - left <= 2 * sqrt(s)
            minima.setdefault(s, {})[t] = (min(n, sqrt(s)) * law[close].min(axis=0)).tolist()
    assert normalization_error < 5e-10
    return {
        "mean_crossings": means, "transport_H": transport,
        "scaled_pair_probability_minima": minima,
        "largest_partner_mass_error": normalization_error,
    }


def sample_crossings(n, times, lengths, seed, sample_count):
    rng = np.random.default_rng(seed)
    rows = np.arange(sample_count)
    step = np.arange(n) < n // 2
    occupations = np.tile(step, (sample_count, 1))
    coverings = [covering_sites(n, length) for length in lengths]
    previous = 0
    crossings = {}
    for t in times:
        counts = rng.poisson((n - 1) * (t - previous), size=sample_count)
        bulk = int(counts.min())
        # Conditional on the Poisson count, the chronological bonds are iid.
        for start in range(0, bulk, 256):
            batch = rng.integers(n - 1, size=(min(256, bulk - start), sample_count),
                                 dtype=np.int16)
            for edges in batch:
                values = occupations[rows, edges]
                occupations[rows, edges] = occupations[rows, edges + 1]
                occupations[rows, edges + 1] = values
        for event in range(bulk, int(counts.max())):
            active = rows[counts > event]
            edges = rng.integers(n - 1, size=len(active))
            values = occupations[active, edges]
            occupations[active, edges] = occupations[active, edges + 1]
            occupations[active, edges + 1] = values
        assert np.all(occupations.sum(axis=1) == n // 2)
        crossings[t] = [np.count_nonzero(occupations[:, left] != occupations[:, right],
                                         axis=1) for left, right in coverings]
        previous = t
    return crossings


def check_small_chain():
    n, times = 8, (1, 4, 16)
    exact = exclusion_laws(n, times)
    simulation = sample_crossings(n, times, (1,), SEED, SAMPLES)
    max_error = 0.0
    for t, law in zip(times, exact):
        frequencies = np.bincount(simulation[t][0], minlength=n // 2 + 1) / SAMPLES
        error = abs(frequencies - law)
        assert np.all(error <= 6 * (np.sqrt(law * (1 - law) / SAMPLES) + 1 / SAMPLES))
        max_error = max(max_error, float(error.max()))
    return {"sites": n, "times": times, "max_bin_error": max_error}


def evidence(n):
    result = semigroup_scan(n)
    if n == 128:
        return result
    sample = sample_crossings(n, TIMES, LENGTHS, SEED + n, SAMPLES)
    spin = np.array([spin_yield(k) for k in range(n // 2 + 1)])
    sampled_rows = {}
    for t in TIMES:
        sampled_rows[t] = []
        for index, counts in enumerate(sample[t]):
            mean = float(counts.mean())
            variance = float(counts.var(ddof=1))
            error = mean - result["mean_crossings"][t][index]
            assert abs(error) <= 6 * sqrt(variance / SAMPLES) + 2 / SAMPLES
            values = spin[counts]
            sampled_rows[t].append({
                "crossing_histogram": np.bincount(counts, minlength=n // 2 + 1).tolist(),
                "mean_crossings": mean, "crossing_variance": variance,
                "mean_error_from_semigroup": error,
                "spin_yield": float(values.mean()),
                "spin_yield_standard_error": float(values.std(ddof=1) / sqrt(SAMPLES)),
            })
    result["samples"] = sampled_rows
    result["seed"] = SEED + n
    return result


def main():
    start = perf_counter()
    small_check = check_small_chain()
    sites = {}
    for n in (128, 256, 512):
        sites[str(n)] = evidence(n)
        print(f"N={n}: partner mass error {sites[str(n)]['largest_partner_mass_error']:.3g}",
              flush=True)
    result = {
        "model": "Rate-one open chain, central cut, blocks of 2*length paired by offset length",
        "times": TIMES, "initial_lengths": LENGTHS, "samples_per_size": SAMPLES,
        "small_check_seed": SEED, "small_chain_sampler_check": small_check,
        "sites": sites,
        "versions": {"numpy": np.__version__, "scipy": scipy.__version__},
    }
    path = ROOT / "data" / "diffusion_window_data.json"
    path.write_text(json.dumps(result, separators=(",", ":")) + "\n", encoding="utf-8")
    print(f"Completed in {perf_counter() - start:.1f} s")


if __name__ == "__main__":
    main()
