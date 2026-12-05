import Mathlib

/-!
# OEIS A364615: powers of 2 whose average decimal digit is a record close to 9/2

Source: https://oeis.org/A364615
Credit: Sudharsan Rajendiran

A364615 lists the numbers `k` such that the average of the decimal digits of `2^k` is closer to
`9/2` than for any smaller power of `2`. Jon E. Schoenfield (July 2023) conjectures that for each
term `k > 1`, `digitsum(2^k) - (9/2) * numberofdigits(2^k)` equals `1/2` if `k` is odd and `-1/2`
if `k` is even.

Conventions: digits are `Nat.digits 10` (the number of digits of `2^k` is the list length, `2^k`
being positive); averages and distances are computed in `ℚ`; closer means strictly closer than for
every `j < k`. This reproduces `0, 1, 2, 8, 14, 20, 29, ...`.
-/

namespace OMA.S_oeis_a364615

/-- The average of the decimal digits of `2^k`. -/
noncomputable def avg (k : ℕ) : ℚ :=
  ((Nat.digits 10 (2 ^ k)).sum : ℚ) / (Nat.digits 10 (2 ^ k)).length

/-- `k` is a term of A364615: the average digit of `2^k` is strictly closer to `9/2` than for every
smaller power of `2`. -/
def IsTerm (k : ℕ) : Prop :=
  ∀ j < k, |avg k - 9 / 2| < |avg j - 9 / 2|

theorem main : ∀ k : ℕ, IsTerm k → 1 < k →
    ((Nat.digits 10 (2 ^ k)).sum : ℚ) - 9 / 2 * (Nat.digits 10 (2 ^ k)).length =
      if Odd k then 1 / 2 else -1 / 2 := by
  sorry

end OMA.S_oeis_a364615
