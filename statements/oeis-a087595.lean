import Mathlib

/-!
# OEIS A087595: smallest n-digit prime p such that dd(p) is also prime

Source: https://oeis.org/A087595
Credit: @max-otc

Claim (conjecture on the page): the sequence is infinite, i.e. for every n ≥ 2 there is an n-digit prime p
such that dd(p) is prime, where dd(k) is the number formed by concatenating the absolute differences of
successive digits of k (leading zeros of the result are dropped, as in a decimal numeral).
Convention: offset 2, so n ranges over n ≥ 2.
Not stated here: the explicit values of the sequence.
-/

namespace OMA.S_oeis_a087595

/-- `dd k`: concatenate the absolute differences of successive decimal digits of `k`.
Digits are taken little-endian (`Nat.digits`), so the list of differences is also little-endian
and `Nat.ofDigits 10` reads it as the concatenated decimal numeral. -/
def dd (k : ℕ) : ℕ :=
  Nat.ofDigits 10
    (List.zipWith (fun a b : ℕ => Int.natAbs ((a : ℤ) - (b : ℤ)))
      (Nat.digits 10 k) (Nat.digits 10 k).tail)

/-- For every n ≥ 2 there is an n-digit prime p with dd p prime (so the sequence is infinite). -/
theorem main :
    ∀ n : ℕ, 2 ≤ n →
      ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime := by
  sorry

end OMA.S_oeis_a087595
