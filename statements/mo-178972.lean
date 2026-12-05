import Mathlib

/-!
On the compact interval [0,1], an equation affine in the parameter can
have strictly increasing, strictly concave endpoint solutions and a midpoint
solution that violates both monotonicity and concavity.
Source: https://mathoverflow.net/q/178972
-/

namespace OMA.S_mo_178972

theorem main : ∃ (f g : ℝ → ℝ → ℝ) (y : ℝ → ℝ → ℝ),
    (∀ k ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Set.Icc (0:ℝ) 1, ∀ t,
      f x t + k * g x t = 0 ↔ t = y k x) ∧
    (∀ k ∈ ({0,1} : Set ℝ), StrictMonoOn (y k) (Set.Icc 0 1) ∧
      StrictConcaveOn ℝ (Set.Icc 0 1) (y k)) ∧
    ¬ MonotoneOn (y (1/2)) (Set.Icc 0 1) ∧ ¬ ConcaveOn ℝ (Set.Icc 0 1) (y (1/2)) := by sorry

end OMA.S_mo_178972
