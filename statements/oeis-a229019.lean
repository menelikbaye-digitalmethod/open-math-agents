import Mathlib

/-!
# OEIS A229019: the conjecture that all terms are positive

Source: https://oeis.org/A229019
Credit: @max-otc

A159559 is the lexicographically first strictly increasing sequence with a(2) = 3 such that a(k) is prime iff k is prime. A229019(n) is the minimal position at which the sequence built the same way, but starting with prime(n) at position 2, merges with A159559. The value is 0 if there is no such position.
Conventions: offset 2, prime(n) = Nat.nth Nat.Prime (n-1). The greedy sequence is `g s j`, the term at position j+2 when the start is s. Merging means the first position where the two sequences agree (they then agree forever). The conjecture is that a n > 0 for all n ≥ 2.
-/

namespace OMA.S_oeis_a229019

/-- Greedy sequence with start `s` at position 2; `g s j` is the term at position `j+2`.
Each next term is the least integer exceeding the previous one whose primality matches that of its position. -/
noncomputable def g (s : ℕ) : ℕ → ℕ
  | 0 => s
  | j + 1 => sInf {m : ℕ | g s j < m ∧ (m.Prime ↔ (j + 3).Prime)}

/-- A229019(n): minimal position k ≥ 2 where the sequence started at prime(n) equals A159559 (start 3); 0 if none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ g (Nat.nth Nat.Prime (n - 1)) (k - 2) = g 3 (k - 2)}

theorem main : ∀ n : ℕ, 2 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a229019
