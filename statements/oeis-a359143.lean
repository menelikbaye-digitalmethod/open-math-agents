import Mathlib

namespace OMA.S_oeis_a359143

open Function

def decimal (n : ℕ) : List ℕ :=
  if n = 0 then [0] else (Nat.digits 10 n).reverse

/-- Negative values encode one leading zero at the next iteration. -/
def step (n : ℤ) : ℤ :=
  let digits := if n < 0 then 0 :: decimal n.natAbs else decimal n.natAbs
  let extra := decimal digits.sum
  let first := digits.headD 0
  let joined := digits ++ extra
  let kept := if first ∈ extra then joined.filter (· != first) else joined
  let value : ℤ := Nat.ofDigits 10 kept.reverse
  if kept.headD 0 = 0 then -value else value

/-- Every nonnegative starting integer eventually reaches zero or
enters a cycle. A repeated value includes the fixed point at zero.
Sources: https://oeis.org/A359143 and https://oeis.org/A359142 -/
theorem main :
    ∀ n : ℕ, ∃ i j : ℕ, i < j ∧ (step^[i]) (n : ℤ) = (step^[j]) (n : ℤ) := by
  sorry

end OMA.S_oeis_a359143
