import Mathlib

/-!
# A383856: Best hypercube dimension for a random segment

Source: https://oeis.org/A383856
Credit: @retiredrats

A uniform direction is obtained by radially projecting a uniform point of the
Euclidean unit ball. Given the direction, a uniform starting point in the cube
gives the product of the allowed coordinate fractions.
-/

namespace OMA.S_oeis_a383856

open MeasureTheory

noncomputable def fitProbability (length d : ℕ) : ℝ :=
  let ball := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1
  let conditional := fun x : EuclideanSpace ℝ (Fin d) =>
    ∏ i : Fin d, max 0 (1 - (length : ℝ) * |x i| / (10 * ‖x‖))
  (∫ x in ball, conditional x) / (volume ball).toReal

/-- A predicted dimension maximizes containment probability over all positive
integer dimensions. Stronger equality or uniqueness claims are unnecessary. -/
def maximizes (length d : ℕ) : Prop :=
  0 < d ∧ ∀ e : ℕ, 0 < e → fitProbability length e ≤ fitProbability length d

theorem main :
    maximizes 11 5 ∧ maximizes 12 6 ∧ maximizes 13 8 ∧
      maximizes 14 9 ∧ maximizes 15 11 ∧ maximizes 16 12 := by
  sorry

end OMA.S_oeis_a383856
