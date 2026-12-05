import Mathlib

/-!
# OEIS A367949: permutation conjecture

Source: https://oeis.org/A367949
Credit: @max-otc

Claim: the lexicographically earliest sequence of distinct positive integers such that sopf(a(n)+a(n+1)) is a perfect square is a permutation of the positive integers.
Conventions: offset 1, a(1) = 1. The sequence is built greedily: a(n+1) is the least unused positive integer k with sopf(a(n)+k) a square. sopf(m) is the sum of the distinct prime factors of m. The statement says a is a bijection from {n ≥ 1} to {m ≥ 1}.
-/

namespace OMA.S_oeis_a367949

/-- Sum of the distinct prime factors. -/
def sopf (n : ℕ) : ℕ := ∑ p ∈ n.primeFactors, p

/-- Greedy next term: least unused positive k with sopf(last + k) a perfect square.
The list holds the terms so far, most recent first. -/
noncomputable def nxt (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ IsSquare (sopf (l.headI + k))}

/-- Terms so far, most recent first; starts with a(1) = 1. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => nxt (build n) :: build n

/-- The sequence a(n), offset 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).headI

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a367949
