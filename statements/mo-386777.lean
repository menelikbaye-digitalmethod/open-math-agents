import Mathlib

/-!
# Growth bounds for the square-root weighted Möbius sum

Source: https://mathoverflow.net/questions/386777
Credit: @romechenko

The subpower pointwise bound follows from the classical Mertens criterion by
partial summation in both directions. For the centered logarithmic mean-square
bound, see Akbary, Ng and Shahabi, https://arxiv.org/abs/1306.1657,
Corollary 1.6(i), Theorem 1.14, and the formula in Section 4 for α = 1/2.
-/

namespace OMA.S_mo_386777

open MeasureTheory

noncomputable def weightedSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / Real.sqrt (n : ℝ)

def PositiveZetaZero := {s : ℂ // riemannZeta s = 0 ∧ 0 < s.im}

/-- The negative second moment of ζ' over the positive ordinates of zeta zeros up to T. -/
noncomputable def inverseDerivativeMoment (T : ℝ) : ℝ :=
  ∑' z : PositiveZetaZero,
    if z.val.im ≤ T then ‖deriv riemannZeta z.val‖⁻¹ ^ 2 else 0

noncomputable def center : ℝ := (riemannZeta (1 / 2 : ℂ))⁻¹ |>.re

/-- Pointwise upper and lower subpower bounds are equivalent to RH. The additional
negative-moment hypothesis gives bounded centered mean square on logarithmic scale. -/
theorem main :
    (RiemannHypothesis ↔
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ x : ℝ, 1 ≤ x →
          -(C * x ^ ε) ≤ weightedSum x ∧ weightedSum x ≤ C * x ^ ε) ∧
    (RiemannHypothesis →
      (∀ z : PositiveZetaZero, deriv riemannZeta z.val ≠ 0) →
      (∃ θ C : ℝ, 1 ≤ θ ∧ θ < 3 - Real.sqrt 3 ∧ 0 < C ∧
        ∀ T : ℝ, 1 ≤ T → inverseDerivativeMoment T ≤ C * T ^ θ) →
      ∃ K : ℝ, 0 < K ∧ ∀ Y : ℝ, 1 ≤ Y →
        (∫ y in 0..Y, (weightedSum (Real.exp y) - center) ^ 2) ≤ K * Y) := by
  sorry

end OMA.S_mo_386777
