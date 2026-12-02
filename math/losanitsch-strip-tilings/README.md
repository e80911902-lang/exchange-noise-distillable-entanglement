# Losanitsch’s triangle in tilings of a five-row strip

[Paper (PDF)](paper/tilings.pdf) · [Paper source](paper/tilings.tex) · [Supplement (PDF)](supplement/conjecture-28.pdf) · [Supplement source](supplement/conjecture-28.tex) · [Code](code/) · [Download paper package (ZIP)](https://github.com/e80911902-lang/math-physics-papers/releases/download/losanitsch-strip-tilings-v1.0/losanitsch-strip-tilings-v1.0.zip)

On a five-row board, the orientations of consecutive blocks encode a tiling up to symmetry and record every point where four brick corners meet. The resulting generating function proves Mathar’s Conjectures 25–30. The supplement develops the two-crossing case and its Lean proof. [Original conjectures](https://arxiv.org/pdf/1311.6135v1#page=36)

## Reproduction

Run `python -B code/verification/check_table55.py` to enumerate tilings. With SymPy installed, add `--algebra` to verify the six rational identities. With Poppler’s `pdftotext` available, pass the path to the original arXiv PDF to compare all 18 row totals and 270 printed entries.

Run `lake build` in [code/lean/](code/lean/) with the pinned Lean 4.36.0 toolchain. Compile the paper with pdfLaTeX and the supplement with XeLaTeX, each twice in its own directory.
