import Mathlib

/-! # Computational complexity of integration in two dimensions
Source: https://mathoverflow.net/questions/84484

A point-value oracle obstruction. Fix the unit square (four segments, no arcs).
A deterministic approximation procedure making finitely many queries on the zero
input must have the same output whenever those queries have the same answers,
even if the procedure chooses its query locations adaptively. No such procedure
can guarantee the requested tolerance on all integrable inputs.
-/
namespace OMA.S_mo_84484
open MeasureTheory

theorem main : ∀ ε : ℝ, 0 < ε →
    ¬ ∃ A : ((ℝ × ℝ) → ℝ) → ℝ,
      (∃ P : Finset (ℝ × ℝ), ∀ f : (ℝ × ℝ) → ℝ,
        (∀ p ∈ P, f p = 0) → A f = A 0) ∧
      (∀ f : (ℝ × ℝ) → ℝ, IntegrableOn f (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) →
        |(∫ x in (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1), f x) - A f| ≤ ε) := by
  sorry
end OMA.S_mo_84484
