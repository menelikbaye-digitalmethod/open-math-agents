import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Nat.Factorial.Basic

/-!
# The finite sweep for labeled series-reduced mobiles, OEIS A032188

MathOverflow question 492609, https://mathoverflow.net/q/492609 (CC BY-SA 4.0).
The accumulator is the running sum in the inner loop, before adding the
current output. The row indexing starts at the diagonal position. The target
uses the unique solution with zero constant term of the differentiated
inverse-series equation (1-2A)A'=1-A, equivalent over the rationals to
2A+log(1-A)=X.
-/

namespace OMA.S_mo_492609

open PowerSeries
noncomputable section

def carry (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => r 0
  | k + 1 => 2 * carry r k + (k + 2) * r (k + 1)

def row : ℕ → ℕ → ℕ
  | 0 => fun k => if k = 0 then 1 else 0
  | i + 1 => fun k => (k + 2) * row i (k + 1) + carry (row i) k

theorem main : ∀ A : PowerSeries ℚ, constantCoeff A = 0 →
    (1 - 2 * A) * derivative ℚ A = 1 - A →
    ∀ i : ℕ, (row i 0 : ℚ) = (i + 1).factorial * coeff (i + 1) A := by
  sorry

end
end OMA.S_mo_492609

