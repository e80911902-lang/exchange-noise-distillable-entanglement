# Losanitsch’s triangle in tilings of a five-row strip

This paper proves Mathar’s Conjectures 25–30 from Table 55. On a five-row board, recording which adjacent blocks have the same orientation gives a binary word. Each one records a point where four brick corners meet, and a reflection reads the word backwards. The paper also proves this correspondence for a family of rectangular bricks. [Paper (PDF)](tilings.pdf) · [LaTeX source](source/tilings.tex) · [Mathar’s original conjectures](https://arxiv.org/pdf/1311.6135#page=36)

- [Literature search, contribution and independent model review (Chinese)](supplement/novelty.md)
- [Detailed proof of Conjecture 28 (Chinese)](supplement/conjecture-28/proof.md)
- [Lean equivalence for every crossing count](lean/MathResearch/MatharTable55.lean) and [formal power-series proof of Conjecture 28](lean/MathResearch/Mathar28.lean)
- [Enumeration and generating-function checks](verification/check_table55.py) and [verification log](verification/verification.txt)

Run `lake build` in `lean/` to check the formal proofs. From this paper’s directory, run `python -B verification/check_table55.py` to enumerate the tilings. The [reproduction instructions](supplement/novelty.md#验证与复现) also cover the printed table and all six rational identities.

Run `sha256sum -c SHA256SUMS` from this directory to verify the reviewed PDF, TeX source, proof and code. The archived logs and review patches retain the [file paths used at the time of review](https://github.com/e80911902-lang/exchange-noise-distillable-entanglement/tree/858243b0edaceb436ca6883521d13d5c94468516/math).
