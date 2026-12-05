import Mathlib.Data.Nat.Prime.Defs

/-!
# OEIS A071066: Palindromic prime pyramids with step size three

Sources: https://oeis.org/A071066 and Honaker and Caldwell, Palindromic Prime
Pyramids, Journal of Recreational Mathematics 30(3), 169–176.
Credit: @lounis1313

The conjecture is that there is no infinite pyramid starting with 2 when each
step adds three decimal digits at each end. The predicted height of about 193
is a heuristic estimate, rather than a numerical bound in the conjecture.
-/

namespace OMA.S_oeis_a071066

/-- Both sides of the current row gain three digits in the next row. -/
def PyramidStep (current next : ℕ) : Prop :=
  let currentDigits := Nat.toDigits 10 current
  let nextDigits := Nat.toDigits 10 next
  nextDigits.length = currentDigits.length + 6 ∧
    (nextDigits.drop 3).take currentDigits.length = currentDigits

theorem main : ¬ ∃ row : ℕ → ℕ,
    row 0 = 2 ∧
    (∀ n, (row n).Prime ∧ (Nat.toDigits 10 (row n)).reverse = Nat.toDigits 10 (row n)) ∧
    (∀ n, PyramidStep (row n) (row (n + 1))) := by
  sorry

end OMA.S_oeis_a071066
