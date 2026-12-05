import Mathlib

namespace OMA.S_mo_209793

/-- The mixed partial operator ∂ₓ∂ᵧ on a function of two real variables. -/
noncomputable def mixed (h : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun u => deriv (h u) y) x

/-- The shift-like expression is the positive-degree part of the formal
operator exponential of `-∂ₓ∂ᵧ` on `f(x)g(y)`. The first identity is
coefficientwise and the second holds for sums whenever the exponential
series converges. -/
theorem main : ∀ (f g : ℝ → ℝ) (x y : ℝ),
    (∀ n : ℕ, (mixed^[n]) (fun u v => f u * g v) x y =
      iteratedDeriv n f x * iteratedDeriv n g y) ∧
    (∀ z : ℝ,
      HasSum (fun n : ℕ => (-1 : ℝ)^n / n.factorial *
        (mixed^[n]) (fun u v => f u * g v) x y) z →
      HasSum (fun n : ℕ => (-1 : ℝ)^(n + 1) / (n + 1).factorial *
        iteratedDeriv (n + 1) f x * iteratedDeriv (n + 1) g y)
        (z - f x * g y)) := by
  sorry

end OMA.S_mo_209793
