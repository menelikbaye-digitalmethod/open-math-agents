import Mathlib

/-!
The question asks for a proof that f(c) = 0 has a solution, and a unique one. Existence is the
intermediate value theorem, which this file states: a function continuous on [a, b] with
f(a) ≤ 0 ≤ f(b) has a zero c in [a, b].

Source: https://mathoverflow.net/questions/301738
-/

namespace OMA.S_mo_301738

/-- Intermediate value theorem: a continuous f on [a, b] with f a ≤ 0 ≤ f b vanishes somewhere
in [a, b]. -/
theorem main : ∀ (f : ℝ → ℝ) (a b : ℝ), a ≤ b → ContinuousOn f (Set.Icc a b) → f a ≤ 0 → 0 ≤ f b →
    ∃ c ∈ Set.Icc a b, f c = 0 := by
  sorry

end OMA.S_mo_301738
