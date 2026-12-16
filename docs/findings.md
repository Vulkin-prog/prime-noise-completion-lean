# Research log

## Lemma 4.1. Bias and variance at a fixed time

[Zenodo 24586581](https://doi.org/10.5281/zenodo.24586581) · `Prime_Noise_v2/main.tex`, lines 340–358 (PDF p. 10)

[`poisson_sign`](../PrimeNoise.lean#L49) · [`monomial_mean`](../PrimeNoise.lean#L71) · [`monomial_covariance`](../PrimeNoise.lean#L119) · [`exp_gap`](../PrimeNoise.lean#L22) · [`bias`](../PrimeNoise.lean#L202) · [`variance_bound`](../PrimeNoise.lean#L230) · [`monomial_bounds`](../PrimeNoise.lean#L263)

Fix any deterministic time $t\ge 0$. The counts have independent Poisson laws of means $ta_p$. The formal proof evaluates the expectation of a single sign by the exponential series. It then uses independence over a finite set of coordinates. Multiplying two monomials cancels the common signs and leaves the symmetric difference. Writing $s=d_i+d_j$ and $r=2g_{ij}$ gives the exact covariance

$$
C_{ij}=\exp(-2t(s-r))-\exp(-2ts).
$$

### A uniform inequality

For $0\le r\le s$ and $z\ge 0$,

$$
s\bigl(\exp(-z(s-r))-\exp(-zs)\bigr)\le r.
$$

To see this, split $s=(s-r)+r$ and bound the factor $1-\exp(-zr)$ first by $zr$, then by one, on the respective summands. This gives

$$
s(1-\exp(-zr)) \le r(1+z(s-r))\le r\exp(z(s-r)).
$$

The proof allows $r=s=0$. Taking $s=\max(d_i,\mu)$ and $r=|d_i-\mu|$ bounds every bias term by $|d_i-\mu|/\mu$. This removes the exceptional fraction $b$ from the bias estimate. For covariance, $0\le C_{ij}\le 1$ and $sC_{ij}\le 2g_{ij}$. If both degrees are at least $\mu/2$, then $s\ge\mu$. The other pairs cost at most $2b$ after normalization. The condition $|c_i|\le1$ suffices in both estimates.

| Quantity | Lemma 4.1 | Bound proved here |
|---|---|---|
| Absolute bias | $b+2D_1/\mu$ | $D_1/\mu$ |
| Variance | $2b+8G/\mu$ | $2b+2G/\mu$ |

The row index is a finite type. Its cardinality is $M$. The prime labels may belong to any type with decidable equality. Only the finite supports enter the product. The lemma includes zero rates, the initial time and empty monomials.

## Remaining work

These are pointwise bounds with constants independent of the deterministic time. Controlling the supremum along a random time path requires the additional argument of Proposition 4.2. The completion theorems remain open in this project.

See the [source concordance](concordance.md) for the other statements. The count of named Lean declarations is independent of the number of numbered results in the article.
