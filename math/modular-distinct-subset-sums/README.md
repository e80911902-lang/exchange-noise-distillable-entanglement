# The one-third bound for modular distinct subset sums

[Paper (PDF)](paper/modular-third.pdf) · [Paper source](paper/modular-third.tex) · [Supplement (PDF)](supplement/effective-bounds.pdf) · [Supplement source](supplement/effective-bounds.tex) · [Code](code/) · [Download paper package (ZIP)](https://github.com/e80911902-lang/math-physics-papers/releases/download/modular-distinct-subset-sums-v1.0/modular-distinct-subset-sums-v1.0.zip)

For fixed $t\ge0$ and sufficiently large $n$, an $n$-element set with distinct subset sums modulo $N=2^n+t$ has maximum at least $N/3+\eta_tN/n$ for some $\eta_t>0$. The supplement gives explicit constants for $0\le t\le5$. [Original conjecture](https://arxiv.org/pdf/2308.03748v1#page=1)

## Reproduction

Run `python -B code/verification/check.py` to reproduce the rational estimates, the small-dimensional counts and the 512-subset example. Lean verifies the finite Fourier estimates, the reduction of irrational frequencies and the full ordinary integer corollary. The compactness, sampling and infinite-product arguments for the general theorem are proved in the paper.

Run `lake build` in [code/lean/](code/lean/) with the pinned Lean 4.36.0 toolchain. Compile the paper with pdfLaTeX and the supplement with XeLaTeX, each twice in its own directory.
