# Reproducing the exchange-noise results

Run the commands below from this `code/` directory. The reference calculations used Python 3.12 and Wolfram Mathematica 14.0. To install the Python packages, run `python -m pip install -r requirements.txt`. The archived data record the software versions, model parameters and random seeds used to generate them. [Python dependencies](requirements.txt)

## Figures, tables and finite-chain checks

| Result | Command | Data and output |
| --- | --- | --- |
| Fig. 1 and finite-chain curves | `python -B python/manuscript_growth_figure.py` | Uses the diffusion data and rational pairing bounds. Writes `results/growth_scaling.pdf` and refreshes [curve data](data/growth_evidence_data.json). |
| Diffusion-window protocol table | `python -B python/summarize_window_rates.py` | Prints eight CSV rows from the [crossing histograms](data/diffusion_window_data.json). Compare with the [published table](data/window_rates.csv). |
| Supplemental Fig. S1, coherent quench | `python -B python/manuscript_quench_figure.py` | Writes `results/quench.pdf` and refreshes the [quench time series](data/quench_data.json) using the [finite-chain comparison](results/natural_singlet_quench.json). |
| Supplemental Fig. S2, pulled-back cut | `python -B python/s13_cut_schematic.py` | Writes `results/s13_cut_schematic.pdf`. |
| Four local spin measurements, Sec. S12 | `python -B python/check_four_blocks.py`, `python -B python/certify_gain.py`, `python -B python/check_fusion_readout.py` | [Finite-chain rows](results/four_block_checks.json) · [Rational gain enclosure](data/gain_certificate.json) · [Successive spin readout](data/fusion_readout.json) |
| Pairing bounds | `python -B python/pairing_moment_certificate.py` and `python -B python/check_full_pairing.py` | [Rational envelopes for 8 and 12 sites](results/pairing_moment_exact_2026-11-05.json) · [Classwise bounds through 14 sites](data/full_pairing_checks.json) |

For the eight-site example in Supplemental Sec. S12 A, select the `physical` row with `N=8, cut=4, offset=1, s=1`. In nats per copy, `B_D` is 0.4132847756, `group_rate` is 0.4193954989, and `unread_upper` is 0.4206925562. The last two values reproduce the endpoints in Eqs. (S53)–(S54).

The figure and table commands use the supplied diffusion data. To regenerate the Poisson histories and two-particle means for 128, 256 and 512 sites, run `python -B python/diffusion_window_evidence.py`. It writes `data/diffusion_window_data.json`.

## Finite-chain positivity certificates

In the complete paper ZIP, the six large certificate inputs are already in `results/`. For a Git checkout, download the original 79,865,874-byte v1.0 data archive and run the restore command below. Its SHA-256 is `8656cdd1e7010d3c766667baa52b409e7fae71bcfb823ea8b6b3f80481f1a295`. The restore command checks the archive and each certificate before placing the inputs in `results/`. [Download reproducibility.zip](https://github.com/e80911902-lang/math-physics-papers/releases/download/v1.0/reproducibility.zip)

```sh
python -B restore_certificates.py "/path/to/reproducibility.zip"
```

| Result | Commands from this directory |
| --- | --- |
| Eight sites, spin 0 (Bruhat-order flows and used edges) | `python -B python/verify_bruhat_matrix.py` followed by `python -B python/verify_bruhat_used_edges.py` |
| Eight sites, spin 1 (uniformization) | `python -B python/ppt_uniformization_check.py` |
| Twelve sites (partial-transpose positivity) | `python -B python/verify_ppt_L12_certificate.py`, using the certificates and the [archived integer bounds](results/ppt_L12_uniform_exact_2026-11-05.json) |

## Spin and graph identities in Sec. S13

Run the following commands with WolframScript. The first compares tagged Poisson evolution with physical covering dynamics and tests the cuts and Haar moments. The second checks the root normalization, the Laplacian null vectors and spin multiplicities through 128 crossing spins. The JSON outputs can be compared with the archived values. [Cut and graph checks](data/mma_checks.json) · [Normalization and spin checks](data/root_checks.json)

```sh
cd results
wolframscript -file ../wolfram/verify_cut.wl
wolframscript -file ../wolfram/root_checks.wl
```

## Building the documents

From `code/`, run `python build_pdfs.py` with pdfLaTeX, BibTeX and REVTeX 4.2 installed. The script builds both bibliographies and resolves references between the documents in a temporary directory. The output pair is `output/paper/main.pdf` and `output/supplement/supplement.pdf`. Use `--output DIR` to choose another parent directory.
