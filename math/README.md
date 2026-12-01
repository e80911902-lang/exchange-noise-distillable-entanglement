# Mathematics

## Losanitsch’s triangle in tilings of a five-row strip

This paper proves Mathar’s Conjectures 25–30 from Table 55. On a five-row board, recording which adjacent blocks have the same orientation gives a binary word. Each one records a point where four brick corners meet, and a reflection reads the word backwards. The paper also proves this correspondence for a family of rectangular bricks. [Paper (PDF)](research/mathar28/paper/tilings.pdf) · [LaTeX source](research/mathar28/paper/tilings.tex) · [Mathar’s original conjectures](https://arxiv.org/pdf/1311.6135#page=36)

- [Literature search, contribution and independent model review (Chinese)](research/mathar28/paper/novelty.md)
- [Detailed proof of Conjecture 28 (Chinese)](research/mathar28/proof.md)
- [Lean equivalence for every crossing count](MathResearch/MatharTable55.lean) and [formal power-series proof of Conjecture 28](MathResearch/Mathar28.lean)
- [Enumeration and generating-function checks](research/mathar28/check_table55.py) and [verification log with SHA-256 digests](research/mathar28/paper/verification.txt)

From this `math/` directory, run `lake build` to check the Lean project and `python -B research/mathar28/check_table55.py` to enumerate tilings directly. To also check the printed table and six rational identities, follow the [reproduction instructions](research/mathar28/paper/novelty.md#验证与复现).
