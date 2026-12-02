# Deleting speed two in the lonely runner problem

[Paper (PDF)](paper/deleting-two.pdf) · [Paper source](paper/deleting-two.tex) · [Supplement (PDF)](supplement/interval-certificates.pdf) · [Supplement source](supplement/interval-certificates.tex) · [Code](code/) · [Download paper package (ZIP)](https://github.com/e80911902-lang/math-physics-papers/releases/download/lonely-runner-deleting-two-v1.0/lonely-runner-deleting-two-v1.0.zip)

For $n\ge5$, replacing speed 2 and one other entry in $1,\dots,n-1$ has one equality case. The speed set $\{1,4,5,6,7,11,13\}$ attains $1/8$. The supplement gives the reduction to finitely many cases and describes the certificates used to check them. [Original question](https://arxiv.org/html/2608.13599v3#S8)

## Reproduction

Run `python -B code/verification/verify.py` to check the finite cases and `python -B code/verification/check_values.py` to reproduce Table 1. The optional `--lean PATH` argument to `verify.py` writes the certificate table. Lean covers the classification for $n\ge5$. The paper also treats $n=3,4$.

Run `lake build` in [code/lean/](code/lean/) with the pinned Lean 4.36.0 toolchain. Compile the paper with pdfLaTeX and the supplement with pdfLaTeX, each twice in its own directory.
