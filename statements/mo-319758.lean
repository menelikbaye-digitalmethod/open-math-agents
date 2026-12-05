import Mathlib

open scoped Topology ContDiff
open Set Filter MeasureTheory

namespace OMA.S_mo_319758

noncomputable def lower (n : ℕ) : ℝ := (1 / 4) ^ (n + 1)

noncomputable def upper (n : ℕ) : ℝ := 2 * lower n

def domain : Set ℝ := ⋃ n, Ioo (lower n) (upper n)

/-- Smooth test coefficients extended by zero off the open set. -/
def test (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ domain

/-- The normalized top-degree integration current on one component. -/
noncomputable def current (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (upper n - lower n)⁻¹ * ∫ x in lower n..upper n, f x

/-- For a top-degree test form on the line, the exterior derivative is zero. -/
noncomputable def flat (n : ℕ) : ℝ :=
  sSup {y : ℝ | ∃ f : ℝ → ℝ, test f ∧ (∀ x, |f x| ≤ 1) ∧ current n f = y}

/-- Uniform mass and boundary mass alone do not make weak convergence imply flat
convergence in a bounded open set. -/
theorem main : IsOpen domain ∧ domain ⊆ Ioo (0 : ℝ) 1 ∧
    (∀ n f, test f → (∀ x, |f x| ≤ 1) → |current n f| ≤ 1) ∧
    (∀ n f, test f → current n (deriv f) = 0) ∧
    (∀ f, test f → ∀ᶠ n in atTop, current n f = 0) ∧
    (∀ n, (1/2 : ℝ) ≤ flat n) ∧ ¬ Tendsto flat atTop (𝓝 0) := by
  sorry

end OMA.S_mo_319758
