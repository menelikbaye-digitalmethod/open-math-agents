import Mathlib

/-!
The question asks for an inverse function theorem for Sobolev maps f ∈ W^{2,n} ∩ W^{1,∞} with
det Df > c > 0. This file states the classical C¹ inverse function theorem it would extend: a map of
ℝⁿ that is strictly differentiable at a with invertible derivative has a local inverse near a.

Source: https://mathoverflow.net/questions/471718
-/

namespace OMA.S_mo_471718

/-- The inverse function theorem in ℝⁿ. -/
theorem main : ∀ (n : ℕ) (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (f' : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (a : EuclideanSpace ℝ (Fin n)),
    HasStrictFDerivAt f (f' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) a →
    ∃ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
      (∀ᶠ x in nhds a, g (f x) = x) ∧ (∀ᶠ y in nhds (f a), f (g y) = y) := by
  sorry

end OMA.S_mo_471718
