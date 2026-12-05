import Mathlib

/-!
# A280183: Positions of pandigital 10-digit numbers after the decimal point in the
decimal expansion of Pi.

Source: https://oeis.org/A280183
Credit: @trnorga

The entry (comment by Eduard Roure Perdices, Jun 16 2021) records the conjecture that
`Pi` is a normal number in base 10, which would imply that the sequence of positions of
pandigital 10-digit blocks in the decimal expansion of `Pi` is infinite. The claim
stated here is that infinitude, which is the assertion the entry makes about this
sequence itself; the normality of `Pi` in base 10 is strictly stronger and is not
needed to state it.

Reading used here: the decimal expansion of `Pi` is 3.1415926535... and its digits after
the decimal point are `piDigit k = floor(10^k * Pi) % 10` for `k >= 1` (the convention of
`statements/oeis-a378625.lean` and `statements/oeis-a037000.lean`); the 10-digit block
starting at position `j >= 1` is pandigital when its ten digits are exactly the digits
0,1,...,9, each occurring once, i.e. when `{piDigit (j+t) : t < 10} = {0,...,9}`.
Leading zeros are allowed, as in the entry: it counts 362577 permutations of {0,...,9}
among the first 10^9 decimal digits, against the expectation 10^9 * 10!/10^10 = 362880,
which is the count for blocks with a leading zero included. So the first term is 60
(the block starting at the 60th digit after the decimal point) and the second is 61.
-/

namespace OMA.S_oeis_a280183

/-- The `k`-th digit after the decimal point of `Pi` (`k >= 1`): `Pi = 3.14159265...` -/
noncomputable def piDigit (k : ℕ) : ℕ := Nat.floor (10 ^ k * Real.pi) % 10

/-- The ten digits of `Pi` starting at position `j >= 1` are pandigital: they are
exactly the ten digits `0, 1, ..., 9`, each once. -/
noncomputable def pandigitalAt (j : ℕ) : Prop :=
  (Finset.range 10).image (fun t : ℕ => piDigit (j + t)) = Finset.range 10

/-- A280183 is infinite: infinitely many positions `j >= 1` start a pandigital 10-digit
block of the decimal expansion of `Pi`. -/
theorem main : Set.Infinite {j : ℕ | 1 ≤ j ∧ pandigitalAt j} := by
  sorry

end OMA.S_oeis_a280183
