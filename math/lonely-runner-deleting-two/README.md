# Deleting speed two in the lonely runner problem

Consider the integer speeds $1,\dots,n-1$ relative to a stationary observer. Remove $2$ and any other speed and replace them by two distinct integers at least $n$. For every $n\ge5$, the observer can attain a distance strictly greater than $1/n$ from every runner, with one exception. The set $\{1,4,5,6,7,11,13\}$ has maximum loneliness $1/8$. Goddyn and Wong listed the exception in 2006. The result classifies this branch of Yuhan Zhang's Question 8.1 without a speed cutoff. [Paper](deleting-two.pdf) · [LaTeX source](source/deleting-two.tex) · [Original question](https://arxiv.org/html/2608.13599v3#S8)

The Lean project proves the real-time inequalities and the numerical classification of maximum loneliness for every parameter in the $n\ge5$ theorem. The smaller dimensions are handled in the paper. From this directory, run the commands below with Lean 4.36.0 and Python 3. [Main theorem](lean/MathResearch/LonelyRunner.lean) · [Literature and review record](supplement/record.md)

~~~sh
cd lean
lake build MathResearch.LonelyRunner.Data
lake env lean MathResearch/LonelyRunner.lean
lake build
cd ..
python -B verification/verify.py
python -B verification/check_values.py
~~~

The Python program uses exact rational arithmetic. Its optional argument `--lean <path>` regenerates the table compiled by Lean. The finite check needs 418 explicit four-parameter tests after the proofs for arbitrarily large speeds. The second program reproduces each row of Table 1 and computes the exact maximum in all 418 cases. [Verification log](verification/verification.txt) · [First proof submitted for review](supplement/proof.md) · [Initial report](supplement/review.json) · [Final report](supplement/review-final.json)

To rebuild the PDF, run `pdflatex -halt-on-error deleting-two.tex` twice from `source/`. Run `sha256sum -c SHA256SUMS` from the paper's directory to verify all archived files.
