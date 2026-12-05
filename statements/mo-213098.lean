import Mathlib

/-! # Poisson algebra automorphisms of a symplectic manifold
https://mathoverflow.net/questions/213098

Counterexample on the standard symplectic plane. An operator on functions restricts to a real-linear Poisson Lie automorphism on smooth functions but moves the constant one and is not a pullback.
-/
namespace OMA.S_mo_213098
open scoped ContDiff
abbrev P := ℝ × ℝ
abbrev F := P → ℝ
noncomputable def bracket (f g : F) (p : P) : ℝ :=
  fderiv ℝ f p (1,0) * fderiv ℝ g p (0,1) - fderiv ℝ f p (0,1) * fderiv ℝ g p (1,0)
theorem main : ∃ T : F → F,
    (∀ f, ContDiff ℝ ∞ f → ContDiff ℝ ∞ (T f)) ∧
    (∀ f, T (T f) = f) ∧ (∀ f g, T (f+g) = T f + T g) ∧
    (∀ (a : ℝ) f, T (a • f) = a • T f) ∧
    (∀ f g, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → T (bracket f g) = bracket (T f) (T g)) ∧
    T 1 ≠ 1 ∧ ¬ ∃ h : P → P, ∀ f, ContDiff ℝ ∞ f → T f = f ∘ h := by sorry
end OMA.S_mo_213098
