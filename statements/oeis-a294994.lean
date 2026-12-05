import Mathlib

/-!
# OEIS A294994: primes, each at Hamming distance at most 2 from the previous one

Source: https://oeis.org/A294994
Credit: Sudharsan Rajendiran

A294994 begins with a(1) = 2; thereafter a(n) is the least prime not already in the sequence such
that the Hamming distance between (the binary expansions of) it and the preceding term is at most 2.
The entry conjectures that this sequence is a permutation of the primes.

Conventions: the Hamming distance of `p` and `q` is the number of 1 bits of `p ^^^ q` (bitwise xor),
computed as the digit sum of `Nat.digits 2 (p ^^^ q)`. `terms k` is the list of the first `k + 1`
terms, newest first; `a n` (offset 1) is the head of `terms (n - 1)`; `a 0` is junk and is not used.
The conjecture is stated as `Set.BijOn a {n | 1 ≤ n} {p | p.Prime}`.
-/

namespace OMA.S_oeis_a294994

/-- Hamming distance of the binary expansions of `p` and `q`. -/
def hamming (p q : ℕ) : ℕ := (Nat.digits 2 (p ^^^ q)).sum

/-- The least prime not in `l` at Hamming distance at most 2 from the newest term `l.headD 2`. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {q : ℕ | q.Prime ∧ q ∉ l ∧ hamming q (l.headD 2) ≤ 2}

/-- `terms k`: the first `k + 1` terms of A294994, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => next (terms k) :: terms k

/-- A294994(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- Conjecture: A294994 is a permutation of the primes. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {p : ℕ | p.Prime} := by
  sorry

end OMA.S_oeis_a294994
