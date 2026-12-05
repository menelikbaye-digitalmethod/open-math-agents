import Mathlib

/-!
# A257717 and A257716 together cover the odd primes

Source: https://oeis.org/A257717

Credit: @max-otc

Claim: the union of the terms of A257717 and A257716 is the set of odd primes (A065091).
Conventions: primes are indexed from 1 (p_1 = 2), so Nat.count Nat.Prime p is the 0-based index of p.
A257717 uses odd-indexed primes (count even) and starts 5, 11.
A257716 uses even-indexed primes (count odd) and starts 3, 7.
'Not included earlier' is read within each sequence on its own.
A history list is kept newest first.
Not stated here: whether the two sequences are disjoint (the conjecture only says union).
-/

namespace OMA.S_oeis_a257717

/-- History (newest first) after n greedy steps. `e` is the required parity of the 0-based prime index
(0: odd-indexed, 1: even-indexed). `s0`, `s1` are the first two terms. Each step takes the smallest prime
of the right index parity not yet in the list such that it plus the last two terms is prime. -/
noncomputable def build (e s0 s1 : ℕ) : ℕ → List ℕ
  | 0 => [s1, s0]
  | n + 1 =>
    let l := build e s0 s1 n
    sInf {p : ℕ | p.Prime ∧ Nat.count Nat.Prime p % 2 = e ∧ p ∉ l ∧
      (p + l.getD 0 0 + l.getD 1 0).Prime} :: l

theorem main :
    {p : ℕ | ∃ n, p ∈ build 0 5 11 n ∨ p ∈ build 1 3 7 n} = {p : ℕ | p.Prime ∧ p ≠ 2} := by
  sorry

end OMA.S_oeis_a257717
