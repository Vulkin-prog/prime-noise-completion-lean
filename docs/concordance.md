# Source concordance

Brice Pouly, [Prime noise, polynomial observations and trace-preserving completion of multiplicative functions](https://doi.org/10.5281/zenodo.24586581). The statement headings and source locations refer to the [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) Zenodo release. This index pairs the printed headings with TeX environments in input order. It includes 31 entries. Labels, when shown, are taken from the statement. A heading may introduce an external input, a conditional statement or a result proved in the paper. The index records their locations without assigning proof status.

Page numbers count PDF pages starting at one. File paths are relative to the root of the source ZIP. [The machine-readable index](statements.json) includes full paths and SHA-256 digests of the inclusive line spans, with LF line endings and no final newline. The `refs` field lists explicit LaTeX cross-references in the statement only. It does not describe the proof dependencies.

## `Prime_Noise_v2.pdf`


### `Prime_Noise_v2/main.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 1.1 | 2 | 69–77 | `Completion of an irreducible trace` |
| Corollary 1.2 | 2 | 93–111 | `Preserved marks` |
| Lemma 2.1 | 6 | 166–175 | `Root-free reservoir: Jordan--Chebotarev and Mertens` |
| Lemma 2.2 | 6 | 198–208 | `Rate budget` |
| Lemma 3.1 | 7 | 240–249 | `Typical degree and influences` |
| Lemma 3.2 | 9 | 306–315 | `Weighted moments` |
| Lemma 4.1 | 10 | 340–358 | `Bias and variance of prime monomials` |
| Proposition 4.2 | 11 | 386–412 | `Temporal concentration after revealing small-prime paths` |
| Theorem 5.1 | 12 | 462–470 | `Affine regularisation against fixed bounded weights` |
| Proposition 5.2 | 13 | 503–522 | `Prime cost and integer disagreement` |
| Corollary 5.3 | 15 | 568–575 | `Sums of two squares` |
| Theorem 6.1 | 16 | 622–632 | `Empirical channel with rational constants` |
| Theorem 6.2 | 17 | 661–670 | `Square-compatible equidistribution` |
| Corollary 6.3 | 17 | 678–684 | `Normality along a polynomial` |
| Proposition 7.1 | 18 | 698–706 | `Local path comparison, averaged over the clocks` |
| Proposition 7.2 | 18 | 718–738 | `Empirical finite-time marginals` |
| Proposition 8.1 | 21 | 831–833 | `Completion from a common reservoir` |

### `Prime_Noise_v2/prime_pairs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 9.1 | 22 | 31–38 | `Separated tests on prime products` |

### `Prime_Noise_v2/bands.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 10.1 | 23 | 14–23 | `Band width and exceptional sign sequences` |
| Corollary 10.2 | 24 | 29–35 | `A protected quadratic trace with separated tests` |

### `Prime_Noise_v2/critical_bit.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 11.1 | 25 | 27–40 | `Transmission of a fixed bias` |
| Lemma 11.2 | 26 | 59–65 | `Damping of the unread primes` |

### `Prime_Noise_v2/near_twists.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 11.3 | 27 | 15–32 | `Stability on the family of dilated boxes` |
| Proposition 11.4 | 28 | 36–47 | `A quantitative estimate on one box` |
| Proposition 11.5 | 28 | 58–67 | `Transfer to squarefree cofactors` |

### `Prime_Noise_v2/periodic_observations.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 12.1 | 29 | 21–28 | `A sharp range for periodic tests` |
| Proposition 12.2 | 30 | 71–74 | `prop:wordperiod` |

### `Prime_Noise_v2/fluctuations.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Theorem 12.3 | 31 | 11–33 | `Rare and Gaussian fluctuations` |
| Corollary 12.4 | 32 | 37–50 | `Recovering the signed mean from two draws` |

### `Prime_Noise_v2/prime_moments.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma A.1 | 33 | 4–8 | `Divisibility at a prime centre` |

### `Prime_Noise_v2/divisor_proofs.tex`

| Statement | PDF page | TeX lines | Heading or label |
|---|---:|---:|---|
| Lemma C.1 | 36 | 4–10 | `The two cofactor projections` |

## Reproduce the source check

Run `python3 scripts/check_sources.py` from the project root, or supply a directory containing the original ZIP and PDF files as its argument. It checks every artifact against [the pinned release](source.json), reads the TeX in memory and verifies the span digests. This is a source-integrity check. Correct interpretation of every statement still requires reading the paper.
