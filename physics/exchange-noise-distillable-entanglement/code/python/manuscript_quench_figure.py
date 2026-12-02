"""Reproduce the eight-site quench figure; no fitted scaling or ED curve.

The figure calculation uses the magnetization-zero physical density matrix.
The one-particle kernel is computed separately. At t=0.4 compare to the
archived, independently counted spin law and negativity.
"""
import json
from pathlib import Path
import numpy as np
from scipy import sparse
from scipy.linalg import eigh, expm
from scipy.sparse.linalg import expm_multiply
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
from coherent_rung_checks import SPINS, kron_all, local_spin
from overlap_counting_checks import swap

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "data"
RATES = np.array([.7, 1.1, .4, 1.3, .8, .5, .9])


def calculate():
    times = np.linspace(0, 4, 81)
    half_h = sum(kron_all([s if j in [i, i+1] else np.eye(2)
                          for j in range(4)]) for i in range(3) for s in SPINS)
    _, vh = eigh(half_h, subset_by_index=(0, 0))
    j2 = sum(s @ s for s in local_spin(4))
    assert np.linalg.norm(j2 @ vh) < 1e-12
    states = np.array([x for x in range(256) if x.bit_count() == 4])
    index = {x: i for i, x in enumerate(states)}
    d = len(index)
    v = np.kron(vh[:, 0], vh[:, 0])[states]
    rho0 = np.outer(v, v.conj()).ravel()
    assert abs(np.trace(rho0.reshape(d, d)) - 1) < 1e-12
    q = np.zeros((8, 8))
    liouv = sparse.csr_matrix((d*d, d*d))
    for a, rate in enumerate(RATES):
        mapped = [index[swap(int(x), a, a+1, 8)] for x in states]
        P = sparse.csr_matrix((np.ones(d), (mapped, np.arange(d))), shape=(d, d))
        liouv += rate * (sparse.kron(P, P, format="csr") - sparse.eye(d*d))
        q[a, a+1] += rate
        q[a+1, a] += rate
        q[a, a] -= rate
        q[a+1, a+1] -= rate
    J, U = eigh(j2)
    drep = np.array([1, 3, 5])
    restrict = np.ix_(states, states)
    projectors = []
    for j in range(3):
        uj = U[:, np.isclose(J, j*(j+1))]
        projectors.append(np.kron(uj @ uj.conj().T, np.eye(16))[restrict])
    data = []
    f = np.array([1.]*4+[0.]*4)
    for t, rr in zip(times, expm_multiply(liouv, rho0, start=0, stop=4, num=len(times))):
        rho = rr.reshape(d, d)
        pj = np.einsum("kij,ji->k", projectors, rho).real
        assert abs(pj.sum()-1) < 1e-11 and pj.min() > -1e-12
        u = expm(t*q) @ f
        H = float(u @ (1-u))
        casimir = H*np.log(5)/12
        bd, bn = float(pj @ np.log(drep)), float(np.log(pj @ drep))
        full = np.zeros((256, 256), dtype=complex)
        full[restrict] = rho
        pt = full.reshape(16, 16, 16, 16).transpose(0, 3, 2, 1).reshape(256, 256)
        en = float(np.log(abs(eigh(pt, eigvals_only=True)).sum()))
        assert en + 1e-11 >= bn >= bd - 1e-11 >= casimir - 2e-11
        data.append(dict(t=float(t), H=H, p_j=pj.tolist(), B_D=bd, B_N=bn, E_N=en, casimir=casimir))
    old = json.loads((ROOT/"results"/"natural_singlet_quench.json").read_text(encoding="utf-8"))
    point = data[8]
    assert abs(point["t"]-old["time"]) < 1e-14
    for key in ["H", "B_D", "B_N", "E_N"]:
        assert abs(point[key]-old[key]) < 1e-10, key
    assert np.max(np.abs(np.array(point["p_j"])-old["independent_exclusion_pj"])) < 1e-10
    return data


def plot(data):
    mpl.rcParams.update({"font.size": 8.5, "font.family": "serif", "mathtext.fontset": "stix",
                         "pdf.fonttype": 42, "axes.linewidth": .7, "xtick.direction": "in",
                         "ytick.direction": "in", "xtick.major.size": 3, "ytick.major.size": 3})
    fig, ax = plt.subplots(figsize=(3.38, 2.06), layout="constrained")
    ts = [d["t"] for d in data]
    styles = [("E_N", r"$E_{\mathrm{N}}$", "#524181", "-"),
              ("B_N", r"$B_{\mathrm{N}}$", "#ac5333", "--"),
              ("B_D", r"$B_{\mathrm{D}}$", "#125d76", "-"),
              ("casimir", "Finite bound", "#525252", "-.")]
    for key, label, color, linestyle in styles:
        ax.plot(ts, [d[key] for d in data], label=label, color=color, ls=linestyle, lw=1.35)
    ax.axvline(.4, color="#8d8d8d", lw=.8, ls=":", zorder=0)
    ax.set(xlim=(0, 4), ylim=(0, 1.03*max(d["E_N"] for d in data)),
           xlabel=r"Time $t$", ylabel="Entanglement (nats)")
    ax.legend(frameon=False, loc="lower right", ncol=2, fontsize=7.9, handlelength=2.1,
              columnspacing=1.2, borderaxespad=.7, labelspacing=.5)
    fig.savefig(ROOT/"results"/"quench.pdf", metadata={"CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    data = calculate()
    plot(data)
    out = {"model": "N=8 joined four-spin Heisenberg ground-state singlets; no Hamiltonian after joining",
           "bond_rates": RATES.tolist(), "numpy": np.__version__, "matplotlib": mpl.__version__,
           "fixed_time_independent_check": True, "points": data}
    (OUT/"quench_data.json").write_text(json.dumps(out, indent=2)+"\n", encoding="utf-8")
    print(json.dumps(data[8], indent=2))
