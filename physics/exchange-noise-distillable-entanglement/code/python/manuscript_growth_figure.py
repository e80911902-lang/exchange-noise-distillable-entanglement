"""Generate Fig. 1 and its finite-size data for the homogeneous dimer chain."""

import json
from fractions import Fraction
from itertools import permutations
from math import comb, log, sqrt
from pathlib import Path

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
import scipy
from matplotlib.patches import Patch
from scipy import sparse
from scipy.sparse.linalg import expm_multiply
from scipy.special import xlogy

from pairing_moment_checks import chain_data
from sharp_rank_checks import exclusion_generator


ROOT = Path(__file__).resolve().parents[1]
RECORD_COLOR = "#1D608E"
UNREAD_COLOR = "#AF4E24"
SPIN_COLOR = "#373B3D"
TOLERANCE = 5e-12


def spin_yield(k):
    value = 0.0
    for r in range(k // 2 + 1):
        dimension = k + 1 - 2 * r
        multiplicity = comb(k, r) - (comb(k, r - 1) if r else 0)
        value += dimension * multiplicity * log(dimension)
    return value / (1 << k)


def laws_at_times(generator, initial, crossing, times, max_crossing):
    law = initial
    previous = 0.0
    laws = []
    for time in times:
        if time > previous:
            law = expm_multiply((time - previous) * generator, law)
        previous = time
        assert np.min(law) >= -TOLERANCE and abs(law.sum() - 1) <= TOLERANCE
        laws.append(np.bincount(crossing, weights=law, minlength=max_crossing + 1))
    return np.asarray(laws)


def exclusion_laws(n, times):
    half = n // 2
    positions, dense_generator = exclusion_generator(half)
    occupancy = np.zeros((len(positions), n), dtype=bool)
    occupancy[np.arange(len(positions))[:, None], positions + half - 1] = True
    crossing = np.count_nonzero(occupancy[:, ::2] != occupancy[:, 1::2], axis=1)
    initial = np.all(positions <= 0, axis=1).astype(float)
    generator = sparse.csr_matrix(dense_generator)
    assert initial.sum() == 1 and initial @ crossing == 0
    assert (generator @ initial) @ crossing == 2
    return laws_at_times(generator, initial, crossing, times, half)


def matching_laws(n, times):
    half = n // 2
    lookups = {k: {p: i for i, p in enumerate(permutations(range(k)))}
               for k in range(0, half + 1, 2)}
    initial, steps, classes = chain_data(n, lookups)
    crossing = np.zeros(len(initial), dtype=int)
    for k, indices in classes.items():
        crossing[indices] = k
    generator = sparse.coo_matrix(
        (np.ones(steps.size), (steps.ravel(), np.tile(np.arange(len(initial)), n - 1))),
        shape=(len(initial), len(initial)),
    ).tocsr() - (n - 1) * sparse.eye(len(initial), format="csr")
    return laws_at_times(generator, initial, crossing, times, half)


def binary_entropy(p):
    return -xlogy(p, p) - xlogy(1 - p, 1 - p)


def four_site_rates(times):
    slow = np.exp(-(3 - sqrt(3)) * times)
    fast = np.exp(-(3 + sqrt(3)) * times)
    x = (slow - fast) / 4
    z = (slow + fast) / 2 + sqrt(3) * x
    p = (1 - z) / 2
    radius = np.minimum(1, np.hypot(x, z))
    yield_spin = p * log(3)
    return yield_spin, yield_spin + binary_entropy(p) - binary_entropy((1 - radius) / 2)


def rate_data():
    certificates = json.loads(
        (ROOT / "results/pairing_moment_exact_2026-11-05.json").read_text(encoding="utf-8")
    )
    certificate_bounds = {row["L"]: Fraction(row["F_upper"]) for row in certificates}
    gap_bounds = {8: Fraction("0.085"), 12: Fraction("0.080")}
    for n, gap in gap_bounds.items():
        # The second Taylor polynomial is a rational lower bound on exp(gap).
        assert certificate_bounds[n] < 1 + gap + gap**2 / 2

    times = np.unique(np.r_[0., np.geomspace(0.02, 64, 191), 1.])
    check_times = np.array([0.037, 0.29, 1.17, 5.4, 18.3])
    rows = {}
    for n in (4, 8, 12):
        occupations = exclusion_laws(n, times)
        comparison = exclusion_laws(n, check_times) - matching_laws(n, check_times)
        error = float(np.max(abs(comparison)))
        assert error < TOLERANCE
        counts = np.arange(n // 2 + 1)
        spin = occupations @ np.array([spin_yield(int(k)) for k in counts])
        record = (occupations @ counts) * log(2)
        row = {
            "crossing_probability": occupations.tolist(),
            "spin_yield": spin.tolist(),
            "shared_record_rate": record.tolist(),
            "matching_law_max_error": error,
        }
        if n == 4:
            analytic_spin, exact_rate = four_site_rates(times)
            analytic_error = float(np.max(abs(analytic_spin - spin)))
            assert analytic_error < TOLERANCE
            assert np.all(spin <= exact_rate + TOLERANCE)
            assert np.all(exact_rate <= record + TOLERANCE)
            row.update(exact_unread_rate=exact_rate.tolist(), four_site_spin_error=analytic_error)
        else:
            upper = np.minimum(spin + float(gap_bounds[n]), record)
            assert np.all(spin <= upper + TOLERANCE)
            row.update(
                certified_gap=float(gap_bounds[n]),
                certificate_F_upper=str(certificate_bounds[n]),
                unread_upper=upper.tolist(),
            )
        rows[str(n)] = row

    return {
        "model": "Homogeneous rate-one open chain, balanced cut between adjacent dimers",
        "units": "Nats per copy",
        "time": times.tolist(),
        "matching_law_check_times": check_times.tolist(),
        "sites": rows,
        "versions": {"numpy": np.__version__, "scipy": scipy.__version__,
                     "matplotlib": matplotlib.__version__},
    }


def draw_window(ax, data):
    times = [t for t in data["times"] if t >= 4]
    row = data["sites"]["512"]
    record = log(2) * np.array([row["mean_crossings"][str(t)][0] for t in times])
    spin = [row["samples"][str(t)][0]["spin_yield"] for t in times]
    errors = [2 * row["samples"][str(t)][0]["spin_yield_standard_error"] for t in times]
    guide_times = np.geomspace(times[0], times[-1], 180)
    ax.loglog(guide_times, log(2) * np.sqrt(2 * guide_times / np.pi), color="#80878D",
              lw=1.2, ls=":", zorder=2)
    ax.loglog(guide_times, np.log(guide_times) / 4 + 0.251923, color="#80878D",
              lw=1.2, ls=":", zorder=2)
    ax.loglog(times, record, color=RECORD_COLOR, marker="o", ms=3, mfc="white",
              lw=1.25, zorder=3)
    ax.errorbar(times, spin, yerr=errors, color=SPIN_COLOR, marker="o", ms=2.5,
                lw=1.15, ls="--", capsize=1.8, zorder=4)
    ax.set(title=r"(a) $N=512$, sampled spin yield", xlabel=r"Dimensionless time $s=at$",
           ylabel="Rate (nats per copy)", xlim=(3.4, 310), ylim=(0.48, 11),
           xticks=[4, 16, 64, 256], xticklabels=["4", "16", "64", "256"],
           yticks=[0.5, 1, 2, 4, 8], yticklabels=["0.5", "1", "2", "4", "8"])


def draw_rates(ax, data, n, label):
    time = np.asarray(data["time"])[1:]
    row = data["sites"][str(n)]
    spin = np.asarray(row["spin_yield"])[1:]
    record = np.asarray(row["shared_record_rate"])[1:]
    record_line, = ax.semilogx(time, record, color=RECORD_COLOR, lw=1.6, zorder=3)
    spin_line, = ax.semilogx(time, spin, color=SPIN_COLOR, lw=1.15, ls="--", zorder=4)
    if n == 4:
        exact_line, = ax.semilogx(time, row["exact_unread_rate"][1:],
                                  color=UNREAD_COLOR, lw=2.15, zorder=3)
        handles = (record_line, spin_line, exact_line)
    else:
        ax.fill_between(time, spin, row["unread_upper"][1:],
                        color=UNREAD_COLOR, alpha=0.21, zorder=2)
        handles = (record_line, spin_line)
    ax.set(title=rf"({label}) $N={n}$", xlim=(0.02, 64), ylim=(0, 2.4),
           xticks=[0.1, 1, 10], xticklabels=["0.1", "1", "10"],
           ylabel="Rate (nats per copy)", xlabel=r"Dimensionless time $s=at$")
    return handles


def main():
    data = rate_data()
    data_path = ROOT / "data" / "growth_evidence_data.json"
    data_path.write_text(json.dumps(data, separators=(",", ":")) + "\n", encoding="utf-8")
    window = json.loads((ROOT / "data" / "diffusion_window_data.json").read_text(
        encoding="utf-8"))
    plt.rcParams.update({
        "font.family": "DejaVu Sans",
        "font.size": 8,
        "mathtext.fontset": "dejavusans",
        "pdf.fonttype": 42,
        "axes.spines.right": False,
        "axes.spines.top": False,
        "axes.titlelocation": "left",
    })
    fig, axes = plt.subplots(2, 2, figsize=(7.0, 3.65), layout="constrained")
    draw_window(axes[0, 0], window)
    record, spin, exact = draw_rates(axes[0, 1], data, 4, "b")
    draw_rates(axes[1, 0], data, 8, "c")
    draw_rates(axes[1, 1], data, 12, "d")
    for ax in axes.flat:
        ax.grid(axis="y", which="major", lw=0.45, color="#D4DCE1")
    band = Patch(facecolor=UNREAD_COLOR, alpha=0.21, edgecolor="none")
    fig.legend((record, spin, exact, band),
               (r"Shared record", r"Spin yield $B_{\mathrm{D}}$",
                r"Exact unread $E_{\mathrm{D}}$", r"Certified unread interval"),
               loc="outside lower center", ncols=4, frameon=False, handlelength=2.1)
    fig.savefig(ROOT / "results" / "growth_scaling.pdf",
                metadata={"Title": "Spin yields, recorded rates, and finite-size distillation"})
    plt.close(fig)
    for n, row in data["sites"].items():
        print(f"N={n}: matching-law agreement {row['matching_law_max_error']:.3g}")


if __name__ == "__main__":
    main()
