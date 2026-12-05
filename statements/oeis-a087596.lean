import Mathlib

/-!
# OEIS A087596: largest n-digit prime p with dd(p) prime

Source: https://oeis.org/A087596
Credit: @max-otc

Here dd(k) is the number formed by concatenating the absolute differences of successive decimal digits of k. Leading zeros are dropped, so the result is read as a natural number. The sequence has offset 2 and its n-th term is the largest n-digit prime p with dd(p) prime.
The conjecture is that the sequence is infinite, stated as: for every n ≥ 2 there is an n-digit prime p with dd(p) prime.
Not stated here: the exact values of the terms.
-/

namespace OMA.S_oeis_a087596

/-- dd k: concatenation of the absolute differences of successive digits of k.
The digit list is little-endian, so pairing it with its tail gives the differences with the last pair least significant. -/
def dd (k : ℕ) : ℕ :=
  Nat.ofDigits 10
    (List.zipWith (fun a b => if a ≤ b then b - a else a - b)
      (Nat.digits 10 k) (Nat.digits 10 k).tail)

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ p : ℕ, p.Prime ∧ (Nat.digits 10 p).length = n ∧ (dd p).Prime := by
  sorry

end OMA.S_oeis_a087596
