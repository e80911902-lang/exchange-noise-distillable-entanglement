"""Draw the pulled-back cut and sample edges of the S13 graph."""
from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Arc, Circle, FancyBboxPatch


def draw():
    plt.rcParams.update({"font.size": 7.4, "pdf.fonttype": 42, "mathtext.fontset": "stix"})
    fig, (cut, graph) = plt.subplots(2, 1, figsize=(3.42, 2.62),
                                     gridspec_kw={"height_ratios": [1.22, 1]})
    fig.subplots_adjust(left=0.015, right=0.99, bottom=0.025, top=0.985, hspace=0.07)
    blue, orange = "#165a82", "#984b16"
    for ax in (cut, graph):
        ax.set_axis_off()

    cut.set_xlim(-0.08, 10)
    cut.set_ylim(-0.10, 2.34)
    cut.text(0, 2.17, "(a)  A last swap across the cut", va="center", weight="bold")
    x = [1.22 + i * 0.89 for i in range(8)]
    mid = (x[3] + x[4]) / 2
    v, s = 1.43, 0.63
    cut.plot([mid, mid], [0.46, 1.91], color="0.45", lw=0.8, ls=(0, (2, 2)))
    cut.text(0.34, v, r"$v$", va="center", ha="center", fontsize=9)
    cut.text(0.34, s, r"$s$", va="center", ha="center", fontsize=9)
    final_sites = [0, 1, 2, 4, 3, 5, 6, 7]
    for start, dest in enumerate(final_sites):
        cut.plot([x[start], x[dest]], [v, s],
                 color="0.22" if start != dest else "0.69", lw=0.85, zorder=1)
    for first in (0, 2, 4, 6):
        crosses = (final_sites[first] < 4) != (final_sites[first + 1] < 4)
        cut.add_patch(Arc(((x[first]+x[first+1])/2, v), x[first+1]-x[first], 0.58,
                          theta1=0, theta2=180, color="0.10" if crosses else "0.69",
                          lw=1.35 if crosses else 0.75))

    def site(ax, at, height, to_a):
        ax.plot(at, height, marker="o" if to_a else "s", ms=4.7,
                markeredgecolor=blue if to_a else orange, markerfacecolor=blue if to_a else "white",
                markeredgewidth=1.1, ls="none", zorder=3)

    for i, dest in enumerate(final_sites):
        site(cut, x[i], v, dest < 4)
        site(cut, x[i], s, i < 4)
        cut.text(x[i], 0.28, str(i + 1), va="center", ha="center", fontsize=6.6)
    for y, a in ((1.42, True), (0.91, False)):
        site(cut, 8.1, y, a)
        cut.text(8.40, y, r"final $A$" if a else r"final $B$", va="center", fontsize=7.3)

    graph.set_xlim(-0.08, 10)
    graph.set_ylim(-0.065, 2.10)
    graph.text(0, 1.96, "(b)  Selected bonds on the longer side", va="center", weight="bold")

    def box(x0, x1, label):
        graph.add_patch(FancyBboxPatch((x0, 0.12), x1-x0, 1.02, boxstyle="round,pad=0.02,rounding_size=0.1",
                                      linewidth=0.7, edgecolor="0.48", facecolor="#f1f3f4", zorder=0))
        graph.text((x0+x1)/2, 1.4, label, ha="center", va="center", fontsize=7.3)

    box(0.17, 3.64, "core")
    box(5.08, 6.87, r"parent $p(i)$")
    box(8.06, 9.86, r"shell $i$")
    graph.text(4.32, 0.64, r"$\cdots$", fontsize=14, va="center", ha="center")
    # The smaller box is the hub; it is a proper subset of the core.
    graph.add_patch(FancyBboxPatch((1.66, 0.23), 1.78, 0.8, boxstyle="round,pad=0.015,rounding_size=0.10",
                                   edgecolor="#335567", facecolor="white", linewidth=0.75, zorder=0))
    graph.text(2.53, 0.87, "hub", va="center", ha="center", fontsize=6.4)
    core = (0.61, 0.63)
    hub = [(1.99, 0.51), (2.94, 0.51)]
    parent = [(5.98, 0.35), (5.98, 0.90)]
    child = [(8.96, 0.35), (8.96, 0.90)]
    for a, b in ([(core, point) for point in hub] + [(hub[0],hub[1])]
                 + [(p, c) for p in parent for c in child]):
        graph.plot([a[0], b[0]], [a[1], b[1]], color="#3c5260", lw=0.85, zorder=1)
    graph.add_patch(Circle((hub[1][0]+0.12, hub[1][1]+0.10), 0.12, fill=False,
                           lw=0.75, edgecolor="#3c5260"))
    for x_coord, y_coord in [core, *hub, *parent, *child]:
        graph.plot(x_coord, y_coord, "o", ms=3.6, color="0.15", zorder=2)
    output = Path(__file__).resolve().parents[1] / "results" / "s13_cut_schematic.pdf"
    fig.savefig(output, metadata={"Title": "Pulled-back cut and selected singlet bonds",
                                 "CreationDate": None, "ModDate": None})
    plt.close(fig)


if __name__ == "__main__":
    draw()
