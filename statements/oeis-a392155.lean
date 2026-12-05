import Mathlib

/-!
# OEIS A392155: greedy sequence with a prime suffix sum at every index

Source: https://oeis.org/A392155
Credit: @max-otc

Claim: a is the lexicographically earliest sequence of distinct positive integers such that for every n ≥ 1, some sum a(k)+...+a(n) with 1 ≤ k ≤ n is prime. The conjecture is that a is a permutation of the positive integers.
Conventions: offset 1. The sequence is built greedily, which gives the lexicographically earliest sequence because a prime not yet used always extends it. Each term is the least unused positive m such that some suffix sum of the list extended by m is prime. The permutation claim is stated as `Set.BijOn a (Set.Ici 1) (Set.Ici 1)`.
-/

namespace OMA.S_oeis_a392155

/-- Next term after the prefix list L: the least positive integer m not in L such that some suffix sum of L ++ [m] is prime. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ ∃ j ≤ L.length, Nat.Prime ((L.drop j).sum + m)}

/-- The prefix of length n of the sequence. -/
noncomputable def pref : ℕ → List ℕ
  | 0 => []
  | n + 1 => pref n ++ [next (pref n)]

/-- The sequence a(n), n ≥ 1 (the value at 0 is a junk 0). -/
noncomputable def a (n : ℕ) : ℕ := (pref n).getD (n - 1) 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a392155
