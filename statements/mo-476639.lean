import Mathlib

namespace OMA.S_mo_476639
/-- Dirichlet problem for an elliptic operator.
Source: https://mathoverflow.net/questions/476639
The operator Δ - 2(x∂ₓ + y∂ᵧ) + 4 on the real plane, identified with ℂ. -/
noncomputable def L (u : ℝ → ℝ → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t => deriv (fun s => u s y) t) x +
  deriv (fun t => deriv (fun s => u x s) t) y -
  2 * (x * deriv (fun s => u s y) x + y * deriv (fun s => u x s) y) +
  4 * u x y

/-- Principal quadratic form of L, whose second-order coefficient matrix is the identity. -/
def principalSymbol (ξ : ℝ × ℝ) : ℝ := ξ.1 ^ 2 + ξ.2 ^ 2

/-- A uniformly elliptic counterexample to uniqueness, even for smooth solutions
and zero boundary data on the unit circle. -/
theorem main :
    (∀ ξ : ℝ × ℝ, ξ ≠ 0 → 0 < principalSymbol ξ) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ ξ : ℝ × ℝ,
      c * (ξ.1 ^ 2 + ξ.2 ^ 2) ≤ principalSymbol ξ) ∧
    ∃ (u v : ℝ → ℝ → ℝ),
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => u p.1 p.2) ∧
      ContDiff ℝ ⊤ (fun p : ℝ × ℝ => v p.1 p.2) ∧
      u 0 0 ≠ v 0 0 ∧
      (∀ x y, x^2 + y^2 < 1 → L u x y = 0) ∧
      (∀ x y, x^2 + y^2 < 1 → L v x y = 0) ∧
      (∀ x y, x^2 + y^2 = 1 → u x y = 0 ∧ v x y = 0) := by sorry
end OMA.S_mo_476639
