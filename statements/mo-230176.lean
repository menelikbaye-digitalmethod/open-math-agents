import Mathlib

namespace OMA.S_mo_230176

/-- A symmetric real kernel is the addition law in a bijective real
coordinate exactly when it can be the addition of a rational vector
space on the real carrier. The rational operations are for the new
addition, independently of the ordinary multiplication of reals. -/
theorem main : ∀ U : ℝ → ℝ → ℝ,
    (∃ f : ℝ ≃ ℝ, ∀ x y : ℝ, f (x + y) = U (f x) (f y)) ↔
    (∃ G : AddCommGroup ℝ,
      (∀ x y, G.add x y = U x y) ∧
      Nonempty (@Module ℚ ℝ (inferInstance : Semiring ℚ) G.toAddCommMonoid)) := by
  sorry

end OMA.S_mo_230176
