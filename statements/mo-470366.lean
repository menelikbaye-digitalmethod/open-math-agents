import Mathlib

/-!
# The weighted isoperimetric inequality on an annulus

Source: https://mathoverflow.net/questions/470366

A smooth simple closed parametrization of the boundary suffices for a
counterexample to the proposed inequality for rectifiable Jordan boundaries.
-/

open InnerProductSpace Set MeasureTheory

namespace OMA.S_mo_470366

theorem main :
    ∃ (inner region outer : Set ℂ) (h : ℂ → ℝ) (γ : ℝ → ℂ),
      IsOpen inner ∧ IsOpen region ∧ IsOpen outer ∧
      IsSimplyConnected inner ∧ IsSimplyConnected outer ∧
      IsCompact (closure inner) ∧ closure inner ⊆ outer ∧
      inner ⊂ region ∧ region ⊂ outer ∧
      (∀ z ∈ closure (outer \ inner), HarmonicAt h z) ∧
      ContDiff ℝ 1 γ ∧ γ 0 = γ (2 * Real.pi) ∧
      InjOn γ (Ioc 0 (2 * Real.pi)) ∧ γ '' Ioc 0 (2 * Real.pi) = frontier region ∧
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.exp (h (γ θ)) * ‖deriv γ θ‖) ^ 2 <
        4 * Real.pi * ∫ z in region \ inner, Real.exp (2 * h z) := by sorry

end OMA.S_mo_470366
