import Mathlib

/-! # Solving equations of motion of holomorphic BF theory - pure gauge in complex coordinates
Source: https://mathoverflow.net/questions/354122

Test the global implication on the standard square complex two-torus, with scalar complex gauge group and B=0. Use parallel frames upstairs: a smooth nonvanishing `p` represents the (0,1)-connection with potential `-(∂̄p)/p`. This has zero (0,2)-curvature locally by construction. It descends precisely when the ratios of its lattice translates to itself are holomorphic. A global pure gauge is a smooth periodic nonvanishing `g` representing the same potential, i.e. `g/p` is holomorphic. These frame criteria use complex differentiability rather than coordinate formulas for ∂̄. -/
namespace OMA.S_mo_354122
open scoped ContDiff
abbrev V := ℂ × ℂ
def shift (a b c d : ℤ) : V := ((a : ℂ) + b * Complex.I, (c : ℂ) + d * Complex.I)
theorem main : ∀ p : V → ℂ, ContDiff ℝ ∞ p → (∀ x, p x ≠ 0) →
    (∀ a b c d, Differentiable ℂ (fun x => p (x + shift a b c d) / p x)) →
    ∃ g : V → ℂ, ContDiff ℝ ∞ g ∧ (∀ x, g x ≠ 0) ∧
      (∀ x a b c d, g (x + shift a b c d) = g x) ∧ Differentiable ℂ (fun x => g x / p x) := by sorry
end OMA.S_mo_354122
