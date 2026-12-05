import Mathlib

/-!
# ODE with non-continuous right hand side

Source: https://mathoverflow.net/questions/85904
Credit: @marcusbuffett
-/

namespace OMA.S_mo_85904

open scoped BigOperators

noncomputable def heaviside (atZero x : ℝ) : ℝ :=
  if x < 0 then 0 else if 0 < x then 1 else atZero

def classicalSolution (f : ℝ × ℝ × ℝ → ℝ) (g y : ℝ → ℝ)
    (atZero : ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, DifferentiableAt ℝ y t ∧
    HasDerivAt (deriv y) (f (t, y t, deriv y t) * heaviside atZero (g (y t))) t

/-- Universal local existence for the Heaviside second-order ODE, with
Lipschitz f and g and one of the usual conventions for the jump value. -/
theorem main :
    ∀ (atZero : ℝ), 0 ≤ atZero → atZero ≤ 1 →
      ∀ (f : ℝ × ℝ × ℝ → ℝ) (g : ℝ → ℝ),
        (∃ K, LipschitzWith K f) → (∃ K, LipschitzWith K g) →
        ∀ t₀ y₀ v₀ : ℝ, ∃ (s : Set ℝ) (y : ℝ → ℝ),
          IsOpen s ∧ t₀ ∈ s ∧ y t₀ = y₀ ∧ deriv y t₀ = v₀ ∧
            classicalSolution f g y atZero s := by
  sorry

end OMA.S_mo_85904
