import Mathlib
/-! On a degenerate SDE in the unit ball. https://mathoverflow.net/questions/368364 -/
namespace OMA.S_mo_368364
variable {n : ℕ}
noncomputable def D (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)
noncomputable def lap (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, deriv (fun t : ℝ => D f i (Function.update x i t)) (x i)
/-- A state-dependent clock multiplies the entire Brownian-with-constant-drift generator by its speed. -/
theorem main : ∀ (n : ℕ) (_ : 0 < n) (c : ℝ), 0 < c →
    ¬ ∃ (speed : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ),
      ∀ (x : Fin n → ℝ), (∑ j, (x j)^2) < 1 → ∀ f : (Fin n → ℝ) → ℝ,
      ContDiff ℝ 2 f → (1 - ∑ j, (x j)^2) * lap f x - c * ∑ j, x j * D f j x =
      speed x * (lap f x / 2 + ∑ j, b j * D f j x) := by sorry
end OMA.S_mo_368364
