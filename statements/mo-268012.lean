import Mathlib
/-! # Bound of higher rank spherical Whittaker function
https://mathoverflow.net/questions/268012

We test the proposed estimate at rank three and spectral parameter (0,0,0).
Stade's GL(3) two-Bessel integral for the Whittaker function divided by the
square root of the modulus is used, up to a fixed positive numerical factor
(which does not affect existence of an implied constant). The Bessel factors
are written using the positive cosh integral for K₀.
-/
namespace OMA.S_mo_268012
open MeasureTheory
noncomputable def kZero (x : ℝ) : ENNReal :=
  ∫⁻ t in Set.Ioi (0:ℝ), ENNReal.ofReal (Real.exp (-x * Real.cosh t))
noncomputable def stade (a b c : ℝ) : ENNReal :=
  ∫⁻ u in Set.Ioi (0:ℝ), kZero (2 * Real.pi * (a/b) * Real.sqrt (1+u^2)) *
    kZero (2 * Real.pi * (b/c) * Real.sqrt (1+u⁻¹^2)) * ENNReal.ofReal u⁻¹

theorem main : ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ a b c : ℝ,
  0 < a → 0 < b → 0 < c → (b ≤ a ∨ c ≤ b) →
  stade a b c ≤ ENNReal.ofReal (C * a ^ A) := by sorry
end OMA.S_mo_268012
