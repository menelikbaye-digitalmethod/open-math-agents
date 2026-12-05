import Mathlib

/-!
# A132113: Multiply previous term by 8 and reverse

Source: https://oeis.org/A132113
-- Credit: @julianibarz

Statement:
Conjecture: a(n)^(1/n) tends to 10. - Vaclav Kotesovec, Jan 03 2020
(FORMULA section), where a(n) = reverse(8 * a(n-1)) with a(1) = 1.

Conventions:
- Offset 1: a(1) = 1, a(n) = reverse(8 * a(n-1)) for n >= 2, where reverse
  reverses the base-10 digits (leading zeros of the reversal are dropped,
  e.g. reverse(10) = 1), as in the Maple and Mathematica (IntegerReverse) code.
  Note a(18) = 28845546953093 has fewer digits than a(17), so drops occur.
- a 0 is a junk value (0) outside the OEIS range; it does not affect the limit.
- The n-th root is the real power (a n : ℝ) ^ (1 / n), and tends to means
  convergence as n tends to infinity.
-/

namespace OMA.S_oeis_a132113

/-- Base-10 digit reversal. -/
def rev (m : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 m).reverse

/-- A132113, offset 1: a(1) = 1, a(n) = rev(8 * a(n-1)). -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => rev (8 * a (n + 1))

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) ^ ((1 : ℝ) / (n : ℝ)))
      Filter.atTop (nhds 10) := by
  sorry

end OMA.S_oeis_a132113
