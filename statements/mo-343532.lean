import Mathlib

/-!
# Monotone coupling between two-sided Gumbel distributions

Source: https://mathoverflow.net/questions/343532
Credit: @zarnab222-dev

For alpha_1 > alpha_2 and b < a the source defines
f_12(x) = exp(alpha_2 (a-x) + alpha_1 (x-b) - e^(a-x) - e^(x-b)) and
f_21(x) = exp(alpha_1 (a-x) + alpha_2 (x-b) - e^(a-x) - e^(x-b)), asks for densities p_x(y) >= 0
with integral over y < x of p_x(y) equal to 1 and integral over x > y of f_12(x) p_x(y) equal to
f_21(y), and states: When alpha_1 - alpha_2 = 1, one such family is given by
p_x(y) = exp(a - y - e^(a-y) + e^(a-x)) 1_{y <= x}. This states that claim: for all real
alpha_1 > alpha_2 with alpha_1 - alpha_2 = 1 and b < a, this p is nonnegative, integrates to 1
over (-infinity, x] for every x, and the integral over (y, infinity) of f_12(x) p_x(y) dx is
f_21(y) for every y.
-/

namespace OMA.S_mo_343532

/-- The (non-normalized) density `f₁₂`. -/
noncomputable def f12 (α₁ α₂ a b x : ℝ) : ℝ :=
  Real.exp (α₂ * (a - x) + α₁ * (x - b) - Real.exp (a - x) - Real.exp (x - b))

/-- The (non-normalized) density `f₂₁`. -/
noncomputable def f21 (α₁ α₂ a b x : ℝ) : ℝ :=
  Real.exp (α₁ * (a - x) + α₂ * (x - b) - Real.exp (a - x) - Real.exp (x - b))

/-- The proposed coupling kernel `p_x(y)`. -/
noncomputable def p (a x y : ℝ) : ℝ :=
  if y ≤ x then Real.exp (a - y - Real.exp (a - y) + Real.exp (a - x)) else 0

theorem main : ∀ α₁ α₂ a b : ℝ, α₂ < α₁ → b < a → α₁ - α₂ = 1 →
    (∀ x y : ℝ, 0 ≤ p a x y) ∧
    (∀ x : ℝ, ∫ y in Set.Iic x, p a x y = 1) ∧
    (∀ y : ℝ, ∫ x in Set.Ioi y, f12 α₁ α₂ a b x * p a x y = f21 α₁ α₂ a b y) := by
  sorry

end OMA.S_mo_343532
