import Mathlib

/-!
# Primality of an ideal in a polynomial ring (MathOverflow 253019)

Source: https://mathoverflow.net/questions/253019
Credit: Sudharsan Rajendiran

Asked by Nils Amend (2016). Fix integers `ℓ ≥ 3`, `r ≥ 2`, `1 ≤ k ≤ ℓ - 1` and complex numbers
`z_1, ..., z_ℓ`, all nonzero and pairwise distinct. In `R = ℂ[x_0, ..., x_ℓ]` consider
`q_i = z_ℓ x_i^r - z_i x_ℓ^r - (z_ℓ - z_i)` for `1 ≤ i < ℓ` and
`p = z_ℓ x_0^(r+k) - x_1 ⋯ x_k (1 - x_ℓ^r)`.
Based on Sage/Singular computations the asker believes that the ideal
`I = (q_1, ..., q_(ℓ-1), p)` is prime; this is the claim stated below.

Conventions: the variables are indexed by `Fin (ℓ + 1)`; `xv ℓ i` is the variable `x_i`
(and `0` for out-of-range `i`, which never occurs). The numbers `z_i` are a function `z : ℕ → ℂ`
of which only the values at `1, ..., ℓ` matter.
-/

namespace OMA.S_mo_253019

open MvPolynomial

/-- The variable `x_i` of `ℂ[x_0, ..., x_ℓ]` (zero if `i > ℓ`, unused). -/
noncomputable def xv (ℓ i : ℕ) : MvPolynomial (Fin (ℓ + 1)) ℂ :=
  if h : i < ℓ + 1 then X ⟨i, h⟩ else 0

/-- `q_i = z_ℓ x_i^r - z_i x_ℓ^r - (z_ℓ - z_i)`. -/
noncomputable def q (ℓ r : ℕ) (z : ℕ → ℂ) (i : ℕ) : MvPolynomial (Fin (ℓ + 1)) ℂ :=
  C (z ℓ) * xv ℓ i ^ r - C (z i) * xv ℓ ℓ ^ r - C (z ℓ - z i)

/-- `p = z_ℓ x_0^(r+k) - x_1 ⋯ x_k (1 - x_ℓ^r)`. -/
noncomputable def p (ℓ r k : ℕ) (z : ℕ → ℂ) : MvPolynomial (Fin (ℓ + 1)) ℂ :=
  C (z ℓ) * xv ℓ 0 ^ (r + k) - (∏ i ∈ Finset.Icc 1 k, xv ℓ i) * (1 - xv ℓ ℓ ^ r)

/-- The ideal `I = (q_1, ..., q_(ℓ-1), p)`. -/
noncomputable def I (ℓ r k : ℕ) (z : ℕ → ℂ) : Ideal (MvPolynomial (Fin (ℓ + 1)) ℂ) :=
  Ideal.span (insert (p ℓ r k z) (q ℓ r z '' Set.Ico 1 ℓ))

theorem main :
    ∀ (ℓ r k : ℕ) (z : ℕ → ℂ), 3 ≤ ℓ → 2 ≤ r → 1 ≤ k → k ≤ ℓ - 1 →
      (∀ i ∈ Finset.Icc 1 ℓ, z i ≠ 0) →
      (∀ i ∈ Finset.Icc 1 ℓ, ∀ j ∈ Finset.Icc 1 ℓ, i ≠ j → z i ≠ z j) →
      (I ℓ r k z).IsPrime := by
  sorry

end OMA.S_mo_253019
