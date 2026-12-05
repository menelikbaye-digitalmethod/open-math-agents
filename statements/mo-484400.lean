import Mathlib

/-! # About the Schauder Estimate in the paper of Yau regarding Calabi's conjecture
https://mathoverflow.net/questions/484400

On the fixed flat complex torus with periods 2π and 2πi we use potentials
φ(z)=u(Re z). Their real Laplacian is u'' and their complex Hessian is u''/4.
A uniform absolute bound on u also bounds its L¹ norm by the fixed volume.
-/
namespace OMA.S_mo_484400
open scoped ContDiff
noncomputable def lap (u : ℝ → ℝ) := deriv (deriv u)

theorem main : ∀ α : ℝ, 0 < α → α < 1 → ∀ K : ℝ, 0 < K →
  ∃ u F : ℝ → ℝ, ContDiff ℝ ∞ u ∧ ContDiff ℝ ∞ F ∧
    Function.Periodic u (2 * Real.pi) ∧ Function.Periodic F (2 * Real.pi) ∧
    (∀ x, |u x| ≤ 1 ∧ |lap u x| ≤ 1 ∧ 1 + lap u x / 4 = Real.exp (F x)) ∧
    ∃ h : ℝ, 0 < h ∧ h ≤ Real.pi ∧ K * h ^ α < |lap u h - lap u 0| := by sorry
end OMA.S_mo_484400
