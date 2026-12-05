import Mathlib

/-! An adaptive stepsize approach to solve numerically ODE with stiffness using complementarity conditions
https://mathoverflow.net/questions/446727 -/

namespace OMA.S_mo_446727

/-- Scalar implicit Euler residual with old state `x` and new state `y`. -/
def eulerRes (f : ℝ → ℝ) (x h y : ℝ) : ℝ := y - x - h * f y

/-- Endpoint-based cap on the step with bounds `a < x < b`. The denominator is
at least one, and increases if the full step violates an endpoint sign condition. -/
noncomputable def adaptiveStep (f : ℝ → ℝ) (x a b H : ℝ) : ℝ :=
  H / max 1 (max (H * f a / (a - x)) (H * f b / (b - x)))

theorem main :
    (∀ H : ℝ, 0 < H → ∃ f : ℝ → ℝ, Continuous f ∧
      ∃ x : ℝ, ¬ ∃ y : ℝ, eulerRes f x H y = 0) ∧
    (∀ (f : ℝ → ℝ) (x a b H : ℝ),
      a < x → x < b → 0 < H → ContinuousOn f (Set.Icc a b) →
      let h := adaptiveStep f x a b H
      0 < h ∧ h ≤ H ∧
      (∃ y ∈ Set.Icc a b, eulerRes f x h y = 0 ∧
        (H - h) * (y - a) * (b - y) = 0) ∧
      (AntitoneOn f (Set.Icc a b) →
        (∃! y : ℝ, y ∈ Set.Icc a b ∧ eulerRes f x h y = 0) ∧
        ∀ k z : ℝ, 0 < k → k ≤ H → z ∈ Set.Icc a b → eulerRes f x k z = 0 → k ≤ h)) ∧
    (∀ (f : ℝ → ℝ) (x H : ℝ), Continuous f → Antitone f → 0 < H →
      ∃! y : ℝ, eulerRes f x H y = 0) := by
  sorry

end OMA.S_mo_446727
