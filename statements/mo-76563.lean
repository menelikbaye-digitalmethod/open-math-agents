import Mathlib

/-!
# Question about analytic curves

Source: https://mathoverflow.net/questions/76563 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: suppose that `gamma : [0, 1] -> C` is an analytic function. Is it true that the
range of `gamma` is either homeomorphic to a line segment or contains a subset homeomorphic to
`S^1`?

`main` states the affirmative answer for nonconstant `gamma`; a disproof would give a nonconstant
analytic curve whose range is neither.

Formalization notes.
* Analytic means real analytic on the closed interval: `gamma` is a function `ℝ → ℂ` that is
  analytic in a neighbourhood of each point of `[0, 1]` (`AnalyticOnNhd ℝ gamma (Set.Icc 0 1)`).
* The range is the image of `[0, 1]` with the subspace topology. A line segment is the interval
  `[0, 1]`; `S^1` is Mathlib's `Circle`.
* A constant `gamma` has a one-point range, which is neither a segment nor contains a circle, so
  the statement is made for curves that are not constant on `[0, 1]`; this is the evident intent
  of the question.
-/

namespace OMA.S_mo_76563

/-- The range of a nonconstant real-analytic curve `[0, 1] → ℂ` is homeomorphic to a segment or
contains a topological circle. -/
theorem main : ∀ γ : ℝ → ℂ, AnalyticOnNhd ℝ γ (Set.Icc 0 1) →
    (∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, γ s ≠ γ t) →
    Nonempty ((γ '' Set.Icc 0 1 : Set ℂ) ≃ₜ (Set.Icc (0 : ℝ) 1 : Set ℝ)) ∨
      ∃ S : Set ℂ, S ⊆ γ '' Set.Icc 0 1 ∧ Nonempty (S ≃ₜ Circle) := by
  sorry

end OMA.S_mo_76563
