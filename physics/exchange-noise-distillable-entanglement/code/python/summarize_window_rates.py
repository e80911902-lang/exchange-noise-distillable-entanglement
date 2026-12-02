"""Reconstruct the diffusion-window protocol table from archived data."""

import csv
import json
import sys
from fractions import Fraction
from math import log, sqrt

from manuscript_growth_figure import ROOT, spin_yield


def spin_estimate(histogram):
    values = [spin_yield(k) for k in range(len(histogram))]
    count = sum(histogram)
    mean = sum(h * value for h, value in zip(histogram, values)) / count
    centered = sum(h * (value - mean) ** 2 for h, value in zip(histogram, values))
    return mean, sqrt(centered / (count * (count - 1)))


def main():
    source = ROOT / "data" / "diffusion_window_data.json"
    sites = json.loads(source.read_text(encoding="utf-8"))["sites"]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("s", "N", "spin_minus_log_over_4", "two_standard_errors",
                     "mean_K_over_sqrt_s", "s_over_b_squared"))
    for s in (4, 16, 64, 256):
        for n in (256, 512):
            row = sites[str(n)]
            sample = row["samples"][str(s)][0]
            mean, error = spin_estimate(sample["crossing_histogram"])
            assert abs(mean - sample["spin_yield"]) < 1e-13
            assert abs(error - sample["spin_yield_standard_error"]) < 1e-13
            mean_k = row["mean_crossings"][str(s)][0]
            writer.writerow((s, n, f"{mean - log(s) / 4:.4f}", f"{2 * error:.4f}",
                             f"{mean_k / sqrt(s):.6f}", Fraction(s, (n // 2)**2)))


if __name__ == "__main__":
    main()
