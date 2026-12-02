# Logarithmic growth of distillable entanglement under exchange noise

[Paper (PDF)](paper/main.pdf) · [Paper source](paper/main.tex) · [Supplement (PDF)](supplement/supplement.pdf) · [Supplement source](supplement/supplement.tex) · [Code and data](code/) · [Download paper package (ZIP)](https://github.com/e80911902-lang/math-physics-papers/releases/download/v1.0/exchange-noise-distillable-entanglement-v1.0.zip)

Consider an open spin-½ chain of adjacent singlet dimers with independent Poisson swaps on neighboring bonds at rate $a$. After the swap history is discarded, the distillable entanglement $E_D$ across any cut lies within a universal additive constant of the yield $B_D$ from measuring the total spin on one side. In the limit $s=at\to\infty$ and $b/\sqrt{s}\to\infty$, with $b$ the length of the shorter side, $E_D=\tfrac14\ln s+O(1)$ nats per copy. A shared record of the final covering gives a yield of order $\sqrt{s}$ in the same window. Theorem 1 states the bound. Supplemental Sec. S13 proves it uniformly in chain length, cut position and time.

## Reading and reproduction

For the links between the two PDFs to work in a local PDF reader, keep `paper/` and `supplement/` side by side. To typeset both documents from this directory, run `python code/build_pdfs.py` with pdfLaTeX, BibTeX and REVTeX 4.2 installed.

The reproduction guide maps each figure, table and finite-chain certificate to its inputs and command. The eight-site example in Sec. S12 A can be run with `python -B code/python/check_four_blocks.py`. [Reproduction guide](code/README.md)
