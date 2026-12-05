import Mathlib

/-!
# `F(λ) = H_p(λ) F(λ^p)` in `F_p[[λ]]` (Proposition 6.2)

Source: arXiv:2611.14502, Abdellah Sebbar and Khalil Besrour, "Zeros of Katz's p-adic Eisenstein
series E2: hypergeometric congruences and isogenies", Proposition 6.2.

This file formalizes a PROVEN result of the paper (Proposition 6.2), not the catalogue's open
question. The catalogue sentence is: "Whether a non-CM zero can have an algebraic j-invariant
remains open."

Setting (Section 6.1 of the paper): `p ≥ 5` is a prime and `r = (p - 1)/2`. The Deuring polynomial
is `H_p(λ) = ∑_{k=0}^{r} binom(r,k)^2 λ^k ∈ F_p[λ]`, and
`F(λ) = ₂F₁(1/2, 1/2; 1; λ) = ∑_{n ≥ 0} a_n λ^n` with `a_n = (1/16^n) binom(2n,n)^2`.

Proposition 6.2 (verbatim). "In F_p[[λ]] one has F(λ) = H_p(λ) F(λ^p)."

Translation choices:
* `F_p[[λ]]` is `PowerSeries (ZMod p)`. The coefficients `a_n` are `p`-integral (`16` is prime to
  `p`), and "in F_p[[λ]]" means their reductions: `a_n ↦ binom(2n,n)^2 · (16^n)⁻¹` in `ZMod p`.
* `F(λ^p)` is the power series whose coefficient of `λ^{pm}` is `a_m` and whose other coefficients
  are `0`.
* `H_p` is a polynomial over `ZMod p`, viewed as a power series by the usual coercion.
-/

namespace OMA.S_arxiv_2611_14502

open PowerSeries

/-- The reduction mod `p` of `a_n = binom(2n,n)^2 / 16^n`. -/
def coeffF (p n : ℕ) : ZMod p := ((n.centralBinom : ℕ) : ZMod p) ^ 2 * ((16 : ZMod p) ^ n)⁻¹

/-- `F(λ) = ₂F₁(1/2,1/2;1;λ)` reduced mod `p`. -/
def F (p : ℕ) : PowerSeries (ZMod p) := PowerSeries.mk (coeffF p)

/-- `F(λ^p)`: coefficient `a_m` at `λ^{pm}`, and `0` at exponents not divisible by `p`. -/
def Fpow (p : ℕ) : PowerSeries (ZMod p) :=
  PowerSeries.mk fun n => if p ∣ n then coeffF p (n / p) else 0

/-- The Deuring polynomial `H_p(λ) = ∑_{k=0}^{r} binom(r,k)^2 λ^k` with `r = (p-1)/2`. -/
noncomputable def H (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
    Polynomial.C (((((p - 1) / 2).choose k : ℕ) : ZMod p) ^ 2) * Polynomial.X ^ k

/-- Proposition 6.2 of arXiv:2611.14502. -/
theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → F p = (H p : PowerSeries (ZMod p)) * Fpow p := by
  sorry

end OMA.S_arxiv_2611_14502
