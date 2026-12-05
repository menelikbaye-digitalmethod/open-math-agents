import Mathlib

/-!
# Legendre sums of odd-degree homogeneous polynomials vanish

Source: https://arxiv.org/abs/2102.12383, Lemma 3.2 (Oliver Schnetz and Karen Yeats,
c_2 invariants of hourglass chains via quadratic denominator reduction)

For an odd prime power q, the paper (Definition 2.8) defines the Legendre symbol of a ∈ 𝔽_q as
the number of x ∈ 𝔽_q with x ^ 2 = a, minus one, and for a polynomial F ∈ ℤ[α_1, ..., α_N] the
Legendre sum (F)_q as the integer sum of the Legendre symbols of F(α) over all α ∈ 𝔽_q ^ N.
Lemma 3.2: if P is a homogeneous polynomial of odd degree and q is an odd prime power, then
(P)_q = 0.

Modelling notes. We keep the paper's own setting: P has integer coefficients in N variables
(any N), and it is evaluated at points of 𝔽_q ^ N via the reduction map ℤ → 𝔽_q
(`MvPolynomial.aeval`). The field 𝔽_q is an arbitrary finite field `F` with `ringChar F ≠ 2`;
these are exactly the fields of odd prime power order. The Legendre symbol is defined literally
as in Definition 2.8 (a count of square roots, minus one), not via Mathlib's `quadraticChar`.
Homogeneity of degree D is `MvPolynomial.IsHomogeneous P D` (the zero polynomial counts as
homogeneous of every degree, for which the claim is trivially true as well).
-/

namespace OMA.S_arxiv_2102_12383

open Finset

universe u

/-- The Legendre symbol of Definition 2.8: the number of square roots of `a` in `F`, minus one. -/
def legendre (F : Type*) [Field F] [Fintype F] [DecidableEq F] (a : F) : ℤ :=
  ((univ.filter fun x : F => x ^ 2 = a).card : ℤ) - 1

/-- The Legendre sum `(P)_q` of Definition 2.8 of an integer polynomial in `N` variables. -/
noncomputable def legendreSum (F : Type*) [Field F] [Fintype F] [DecidableEq F] {N : ℕ}
    (P : MvPolynomial (Fin N) ℤ) : ℤ :=
  ∑ α : Fin N → F, legendre F (MvPolynomial.aeval α P)

theorem main : ∀ (F : Type u) [Field F] [Fintype F] [DecidableEq F], ringChar F ≠ 2 →
    ∀ (N : ℕ) (P : MvPolynomial (Fin N) ℤ) (D : ℕ), P.IsHomogeneous D → Odd D →
      legendreSum F P = 0 := by
  sorry

end OMA.S_arxiv_2102_12383
