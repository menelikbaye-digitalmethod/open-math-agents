import Mathlib

/-!
# OEIS A218086: Mersenne prime exponents whose prime index is `1` or a Mersenne prime exponent

Source: https://oeis.org/A218086
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

The sequence lists the Mersenne prime exponents of prime index equal to `1` or to another
Mersenne prime exponent: `2, 3, 5, 17, 127` (no others `< 24036584`). The entry gives the formal
definition `{n ∈ ℕ | 0 < d(2^n - 1) < 3 and 0 < d(2^π(n) - 1) < 3}`, with `d` the divisor
counting function and `π` the prime counting function, and states the conjecture: this sequence
is complete.

Conventions:
* `d(m)` is `m.divisors.card` (so `d(0) = 0` and `0 < d(m) < 3` means `m = 1` or `m` prime), and
  `π(n)` is `Nat.primeCounting n`. The set in `main` is the entry's formal definition verbatim.
* Complete means that the set is exactly `{2, 3, 5, 17, 127}`.
-/

namespace OMA.S_oeis_a218086

/-- The entry's formal definition: `0 < d(2^n - 1) < 3` and `0 < d(2^π(n) - 1) < 3`. -/
def IsTerm (n : ℕ) : Prop :=
  0 < (2 ^ n - 1).divisors.card ∧ (2 ^ n - 1).divisors.card < 3 ∧
    0 < (2 ^ Nat.primeCounting n - 1).divisors.card ∧ (2 ^ Nat.primeCounting n - 1).divisors.card < 3

/-- The conjecture stated in the entry: the sequence is complete, i.e. it is exactly
`2, 3, 5, 17, 127`. -/
theorem main : {n : ℕ | IsTerm n} = {2, 3, 5, 17, 127} := by
  sorry

end OMA.S_oeis_a218086
