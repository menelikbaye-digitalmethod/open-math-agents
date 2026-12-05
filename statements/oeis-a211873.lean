import Mathlib

namespace OMA.S_oeis_a211873

/-- Evaluate a list of digits, given most significant first. -/
def fromDigits (b : ℕ) (digits : List ℕ) : ℕ :=
  digits.foldl (fun value digit => value * b + digit) 0

/-- For terms of A211873 greater than five, [2;3;5] is prime when
read in that base. -/
theorem main : ∀ b : ℕ, Nat.Prime (2 * b ^ 2 + 3 * b + 5) →
    5 < b → Nat.Prime (fromDigits b [2, 3, 5]) := by
  sorry

end OMA.S_oeis_a211873
