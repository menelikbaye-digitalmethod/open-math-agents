import Mathlib

/-!
# Ranks of the syzygy bundles and the coefficients of the syzygy divisors

Source: https://arxiv.org/abs/1807.05121 (Christian Bopp, Michael Hoff, The relative canonical
resolution: Macaulay2-package, experiments and conjectures; Theorem 1.3, Proposition 1.4,
Theorem 3.1 and Remark 3.2)

> (Theorem 1.3, Schreyer) ... with $N_i=\bigoplus_{j=1}^{\beta_i}\mathcal O_{\mathbb P^1}(a_j^{(i)})$
> and $\beta_i=\frac{i(k-2-i)}{k-1}\binom{k}{i+1}$.

> (Proposition 1.4, Bopp-Hoff) The degree of the bundle $N_i$ of rank
> $\beta_i=\frac{k}{i+1}(k-2-i)\binom{k-2}{i-1}$ in the relative canonical resolution ...

> (Theorem 3.1, Deopurkar-Patel) Let $i$ be an integer with $1\le i\le k-3$. ...
> $A_i = \frac{(k-2)(k-3)}{6(i+1)(k-i-1)}\cdot \binom{k-4}{i-1}^2.$

> (Remark 3.2) One can easily check that the number $A_i$ in Theorem 3.1 is precisely
> $A_i=\frac{1}{6k}\cdot \mathrm{rk}\, N_i \cdot \binom{k-4}{i-1}$

What is stated: for all integers `k, i` with `1 ≤ i ≤ k - 3`, (a) the two closed formulas the
paper gives for the rank `β_i = rk N_i` (Schreyer's, from Theorem 1.3, and the one of
Proposition 1.4) agree, and (b) the Remark: the coefficient `A_i` of Theorem 3.1 equals
`(1/(6k)) · rk N_i · C(k-4, i-1)`. Only these numerical identities are stated; the geometry
(resolutions, Hurwitz spaces, divisor classes) is not formalized.

Conventions: all quantities are computed in `ℚ`; `Nat.choose` is the binomial coefficient; the
natural-number subtractions `k - 4`, `k - 2`, `i - 1` inside the binomials are exact under the
hypotheses `1 ≤ i` and `i + 3 ≤ k`, and every other subtraction is done in `ℚ`.
-/

namespace OMA.S_arxiv_1807_05121

/-- Schreyer's formula `β_i = i (k-2-i)/(k-1) · C(k, i+1)` (Theorem 1.3). -/
def betaSchreyer (k i : ℕ) : ℚ :=
  (i : ℚ) * ((k : ℚ) - 2 - i) / ((k : ℚ) - 1) * (Nat.choose k (i + 1) : ℚ)

/-- The rank of `N_i` as written in Proposition 1.4: `k/(i+1) · (k-2-i) · C(k-2, i-1)`. -/
def rankN (k i : ℕ) : ℚ :=
  (k : ℚ) / ((i : ℚ) + 1) * ((k : ℚ) - 2 - i) * (Nat.choose (k - 2) (i - 1) : ℚ)

/-- The coefficient `A_i = (k-2)(k-3)/(6(i+1)(k-i-1)) · C(k-4, i-1)^2` of Theorem 3.1. -/
def coeffA (k i : ℕ) : ℚ :=
  ((k : ℚ) - 2) * ((k : ℚ) - 3) / (6 * ((i : ℚ) + 1) * ((k : ℚ) - i - 1)) *
    (Nat.choose (k - 4) (i - 1) : ℚ) ^ 2

theorem main : ∀ k i : ℕ, 1 ≤ i → i + 3 ≤ k →
    betaSchreyer k i = rankN k i ∧
      coeffA k i = 1 / (6 * (k : ℚ)) * rankN k i * (Nat.choose (k - 4) (i - 1) : ℚ) := by
  sorry

end OMA.S_arxiv_1807_05121
