import Mathlib

/-! # Picard and Rosati for elliptic curves
https://mathoverflow.net/questions/417267

We use the endomorphism-algebra description in characteristic zero: the
rational endomorphism algebra is either ℚ or an imaginary quadratic field.
On the latter we use the basis 1, √(-d). The Rosati involution (dual
endomorphism transported by the canonical polarization) is a positive
involution: the field trace of x x† is positive for nonzero x.
-/
namespace OMA.S_mo_417267

theorem main : (∀ r : ℚ ≃ₐ[ℚ] ℚ, ∀ x, r x = x) ∧
    (∀ (K : Type*) [Field K] [Algebra ℚ K] (u : K) (d : ℚ), 0 < d →
      u * u = -algebraMap ℚ K d → (∀ x : K, ∃ a b : ℚ,
        x = algebraMap ℚ K a + algebraMap ℚ K b * u) →
      ∀ r : K ≃ₐ[ℚ] K, (∀ x : K, x ≠ 0 → 0 < Algebra.trace ℚ K (x * r x)) →
      ∀ a b : ℚ, r (algebraMap ℚ K a + algebraMap ℚ K b * u) =
        algebraMap ℚ K a - algebraMap ℚ K b * u) := by sorry

end OMA.S_mo_417267
