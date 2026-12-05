import Mathlib

/-!
# Removing leading zeroes by Katalan lowering operators

Jonah Blasiak, Jennifer Morse, and George H. Seelinger,
*K-theoretic Catalan functions*, Lemma 3.6.
https://arxiv.org/abs/2010.01759

The series for k at level b is the complete homogeneous series times
(1 - X) to the power -b. Multiplication by (1 - X) realizes one
application of 1 minus the lowering operator on its coefficients.
The identity is stated in every finite alphabet, which determines the
symmetric-function identity.
-/

namespace OMA.S_arxiv_2010_01759

open PowerSeries
open scoped BigOperators

noncomputable def loweringUnit (R : Type*) [CommRing R] : (PowerSeries R)ˣ where
  val := 1 - X
  inv := invOfUnit (1 - X) 1
  val_inv := mul_invOfUnit _ _ (by simp)
  inv_val := invOfUnit_mul _ _ (by simp)

noncomputable def kSeries (n b : ℕ) : PowerSeries (MvPolynomial (Fin n) ℤ) :=
  (loweringUnit (MvPolynomial (Fin n) ℤ) ^ (-(b : ℤ))).val *
    PowerSeries.mk (MvPolynomial.hsymm (Fin n) ℤ)

noncomputable def integerCoeff {R : Type*} [Semiring R] (m : ℤ) (f : PowerSeries R) : R :=
  match m with
  | .ofNat k => coeff k f
  | .negSucc _ => 0

theorem main : ∀ (n r s : ℕ), 0 < s → ∀ (γ : Fin s → ℤ),
    (∏ j : Fin s, integerCoeff (γ j) ((1 - X) ^ r * kSeries n (r + j.val))) =
    ∏ j : Fin s, integerCoeff (γ j) (kSeries n j.val) := by
  sorry

end OMA.S_arxiv_2010_01759
