# The one-third bound for modular distinct subset sums

For every fixed nonnegative integer $t$ and all sufficiently large $n$, write $N=2^n+t$. If all subset sums of an $n$-element set of positive integers are distinct modulo $N$, its maximum is at least $N/3+\eta_t N/n$ for a constant $\eta_t>0$. This proves Conjecture 1.1 of Cambie, Gao, Kim and Liu. The general constants are existential. [Manuscript](modular-third.pdf) · [LaTeX source](source/modular-third.tex) · [Original conjecture](https://arxiv.org/pdf/2308.03748v1)

The proof converts the missing residues into a finite exponential sum. Multiplying by finite geometric sums reduces finitely many irrational frequencies independently. Jensen’s formula forces the resulting sampled product to be a finite exponential polynomial, contradicting the continuous change of its argument on the negative imaginary axis. Section 6 also obtains an explicit index bound for ordinary integer subset sums.

## Reproduction

The Lean project pins Lean and mathlib to v4.36.0. From the lean directory, build the package and print the axiom dependencies of the checked theorems with

~~~sh
lake build
lake env lean MathResearch/ModularSubsetSums.lean
lake env lean MathResearch/ModularFrequencyLimits.lean
lake env lean MathResearch/ModularIntegerSums.lean
~~~

The twenty axiom reports in the three modules use only standard Lean and mathlib axioms. The first module covers the finite Fourier identities, deficit and moment estimates, and the obstruction to a nonzero limit from a diverging continuous argument. The second proves nondecay of a finite unit-base exponential sum and the individual shortening of irrational frequencies with exact integer samples. The third proves the entire ordinary integer statement, Corollary 6.1, including the explicit index threshold. Compactness of the profiles, the sampling uniqueness theorem and divergence of the argument of the infinite product are proved analytically in the manuscript. [Finite estimates and winding](lean/MathResearch/ModularSubsetSums.lean) · [Frequency reduction](lean/MathResearch/ModularFrequencyLimits.lean) · [Integer corollary](lean/MathResearch/ModularIntegerSums.lean) · [Verification log](verification/verification.txt)

From the paper directory, verify the finite rational constants and small-dimensional examples with

~~~sh
python verification/check.py
~~~

The program also checks the published 512-subset example with 104 missing residues. In the source directory, run pdflatex on modular-third.tex twice to rebuild the manuscript.

## Supplementary material

The small-parameter argument supplies explicit constants for $0\le t\le5$. The intermediate notes preserve an earlier necessary condition and its application for $t\le10$. The proof for all fixed $t$ is in the manuscript. [Explicit bound](supplement/proof.md) · [Irrational limit points](supplement/irrational-limits.md) · [Ten missing residues](supplement/ten-holes.md)

A fresh Gemini review evaluated the proof, then checked the revisions and accepted the final manuscript with no substantive objections. The research record documents the literature search and the scope of the model reviews. [Research record](supplement/record.md) · [Initial review of the main proof](supplement/review-main.json) · [Final report](supplement/review-final.json)

A separate Codex CLI session reconstructed the limiting argument and the ordinary integer corollary from the manuscript and Lean sources. It accepted the mathematics and suggested two clarifications on the tail logarithm and the continuous argument. Both estimates are detailed in the research record. [Codex CLI referee report, in Chinese](supplement/review-codex.md) · [Responses to the two suggestions](supplement/record.md#codex-cli-独立审稿2026-年-12-月-2-日)
