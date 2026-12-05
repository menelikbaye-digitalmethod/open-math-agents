import Mathlib

/-! # Integrating a function of distance between a set and its neighbourhood
Source: https://mathoverflow.net/questions/418215

For every comparison radius up to ε we give a volume-only lower bound. For a positive kernel this bound is positive when the prescribed volume is smaller than that of the comparison ball. Nonnegative kernels may be extended-valued (singular at zero).
-/
namespace OMA.S_mo_418215
open MeasureTheory Metric Set

theorem main : ∀ (d : ℕ), 2 ≤ d → ∀ (A : Set (EuclideanSpace ℝ (Fin d))),
    MeasurableSet A → 0 < volume A → ∀ (ε r : ℝ), 0 < r → r ≤ ε →
    ∀ (f : ℝ → ENNReal), Antitone f →
    (f r * (volume (ball (0 : EuclideanSpace ℝ (Fin d)) r) - volume A)) * volume A ≤
      ∫⁻ x in thickening ε A \ A, ∫⁻ y in A, f (dist x y) := by sorry
end OMA.S_mo_418215
