import Mathlib
/-! # A stable one-dimensional semilinear dynamical system
For n=1 and unit normal +1, the update is ax when ax≤0 and zero otherwise.
If 0<a<1, every orbit converges to zero, with geometric bound aⁿ|x₀|.
This is a concrete stable case of the system in the question.
Source: https://mathoverflow.net/questions/360638
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_360638
noncomputable def step (a x : ℝ) : ℝ := if 0 < a*x then 0 else a*x
noncomputable def orbit (a x : ℝ) : ℕ → ℝ
  | 0 => x
  | n+1 => step a (orbit a x n)
theorem main : ∀ a x : ℝ, 0 < a → a < 1 →
  (∀ n, |orbit a x n| ≤ a^n*|x|) ∧
  Filter.Tendsto (orbit a x) Filter.atTop (nhds 0) := by sorry
end OMA.S_mo_360638