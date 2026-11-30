# Logarithmic growth of distillable entanglement under exchange noise

Research preprint and reproducibility materials. The model is an even open spin-½ chain initialized in adjacent singlet dimers. Each nearest-neighbor bond undergoes independent Poisson swaps at the same rate $a$. After the swap history is discarded, how many Bell pairs can two parties distill across a single cut?

If $B_D$ is the yield from measuring the total spin on one side, the paper proves $B_D \le E_D \le E_R \le B_D+C$ with a single constant independent of chain length, cut position and time. In the joint limit $s=at\to\infty$ and $b/\sqrt{s}\to\infty$, where $b$ is the shorter side, the complete mixed state's distillable entanglement is $\tfrac14\ln s+O(1)$ nats per copy. With a shared record of the final covering, the rate instead grows on the scale $\sqrt{s}$ in the same window. The unknown additive constant for the complete state is discussed in Sec. II B and Supplemental Sec. S13.

## Read the paper

| File | Contents |
| --- | --- |
| [English manuscript](main.pdf) | Model, main theorem, operational interpretation, and numerical examples |
| [English Supplemental Material](supplement.pdf) | Technical results S1–S13, including the proof of the size-uniform additive bound |
| [English LaTeX source](source/) | Text, bibliography, figures, and build instructions |

Download `main.pdf` and `supplement.pdf` to the same folder to use their links to each other. To build the English PDFs in a clean directory, follow [BUILD.txt](source/BUILD.txt).

To follow the sharp bound, start with the local entropy estimate behind Eq. (6) in Sec. III. Its time-integrated form is Eq. (S62) in the supplement. In Eq. (S63), the final segment of swaps pulls the cut back to an earlier time, where the cost of averaging small groups of sites is controlled on the mixed state. The two spectral estimates in Eq. (S67) then bound the expected logarithmic term in Eq. (S69). Figure 1(a) displays the spin-protocol and shared-record yields. The universal constant $C$ has no numerical value in the paper.

## Reproduce the calculations

Download [reproducibility.zip](https://github.com/e80911902-lang/exchange-noise-distillable-entanglement/releases/download/v1.0/reproducibility.zip) and extract it. The README inside the archive maps the paper's figures, finite-chain certificates, Mathematica checks and eight-site example to the exact programs, inputs and saved outputs. The calculation programs use Python with NumPy, SciPy and Matplotlib, or Wolfram Mathematica, as listed there.

For the eight-site example in Supplemental Sec. S12 A, run this in the extracted archive's root directory.

```sh
python -B reviews/four_block_distillation_2026-11-19/check_four_blocks.py
```

At $N=8$, cut $4|4$, offset $1$, and $s=1$, the spin protocol yields $0.4132847756$ nats per copy. The four-interval protocol yields $0.4193954989$, and the complete unread state lies between that yield and $0.4206925562$. The finite example illustrates the bounds. The proof for arbitrary size is in S13.

[SHA256SUMS](SHA256SUMS) gives SHA-256 digests for the PDFs, source files and release archive. To verify all files with `sha256sum -c SHA256SUMS`, download `reproducibility.zip` beside `main.pdf` in a copy of this repository. The archive also has its own checksum list for its contents.
