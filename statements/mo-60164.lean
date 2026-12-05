import Mathlib

/-!
The question asks for a form of Brouwer's fixed point theorem in general topology. This file states
the theorem's one-dimensional case: every continuous map of [0, 1] into itself has a fixed point.

Source: https://mathoverflow.net/questions/60164
-/

namespace OMA.S_mo_60164

/-- Brouwer's fixed point theorem in dimension one. -/
theorem main : ∀ f : ℝ → ℝ, ContinuousOn f (Set.Icc 0 1) →
    Set.MapsTo f (Set.Icc 0 1) (Set.Icc 0 1) → ∃ x ∈ Set.Icc (0 : ℝ) 1, f x = x := by
  sorry

end OMA.S_mo_60164
