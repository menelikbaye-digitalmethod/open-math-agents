import Mathlib

namespace OMA.S_mo_397935

open scoped NNReal ENNReal

/-- The cube with the maximum metric on coordinates. -/
abbrev Cube (n : ℕ) := Fin n → Set.Icc (-1 : ℝ) 1

/-- Vector-valued Hölder ball, using the maximum norm on the target and the
full Hölder norm (uniform norm plus Hölder seminorm). -/
def holderBall (n m : ℕ) (α L r : ℝ) : Set C(Cube n, Fin m → ℝ) :=
  {f | (∀ x i, |f x i| ≤ r) ∧ ∃ H : ℝ, 0 ≤ H ∧ ‖f‖ + H ≤ L ∧
    ∀ x y, dist (f x) (f y) ≤ H * dist x y ^ α}

/-- A lower bound for the number of uniform balls in any external cover.
The exponent grows at least as fast as a constant times ε^(-n/α). -/
theorem main :
    ∀ (n m : ℕ) (_ : 0 < n) (_ : 0 < m) (α L r : ℝ),
    0 < α → α ≤ 1 → 0 < L → 0 < r →
    ∀ ε : ℝ≥0, 0 < ε → 3 * (ε : ℝ) ≤ r → 6 * (ε : ℝ) ≤ L →
    (2 : ℕ∞) ^ (m * (⌊(L / (6 * (ε : ℝ))) ^ α⁻¹⌋₊ + 1) ^ n) ≤
      Metric.externalCoveringNumber ε (holderBall n m α L r) := by
  sorry

end OMA.S_mo_397935
