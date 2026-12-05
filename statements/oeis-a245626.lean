import Mathlib

/-!
# OEIS A245626: prime race between primes with more digits 1 than 3 and vice versa

Source: https://oeis.org/A245626
Credit: Sudharsan Rajendiran

A245626(n) is 1 (resp. 3) if among the primes up to `2^n` the number of primes having more
decimal digits 1 than digits 3 (A245622) is larger (resp. smaller) than the number of primes having
more digits 3 than digits 1 (A245623), and 0 if the two counts are equal.
Vladimir Shevelev (Jul 2014) remarked that it is natural to conjecture that, beginning with
`n = 4`, `a(n) = 0` or `1`.

We state the conjecture in the equivalent form: for every `n ≥ 4`, the number of primes
`p ≤ 2^n` with more digits 3 than digits 1 is at most the number of primes `p ≤ 2^n` with more
digits 1 than digits 3. The definition of `a` follows the PARI program of the entry (offset 0);
digits are decimal, counted with `List.count` on `Nat.digits 10`.
-/

namespace OMA.S_oeis_a245626

/-- Number of primes `p ≤ 2^n` whose decimal expansion has more digits `d` than digits `e`. -/
def race (d e n : ℕ) : ℕ :=
  ((Finset.range (2 ^ n + 1)).filter fun p =>
    p.Prime ∧ (Nat.digits 10 p).count e < (Nat.digits 10 p).count d).card

/-- A245626(n): 1 if more primes up to `2^n` have more 1's than 3's, 3 if fewer, 0 if equal. -/
def a (n : ℕ) : ℕ :=
  if race 3 1 n = race 1 3 n then 0 else if race 1 3 n < race 3 1 n then 3 else 1

theorem main : ∀ n : ℕ, 4 ≤ n → (a n = 0 ∨ a n = 1) ∧ race 3 1 n ≤ race 1 3 n := by
  sorry

end OMA.S_oeis_a245626
