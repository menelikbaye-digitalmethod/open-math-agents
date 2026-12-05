import Mathlib

/-!
# A367950: greedy sequence with sopf(a(n)+a(n+1)) a perfect cube

Source: https://oeis.org/A367950

Credit: @max-otc

Claim: the sequence (lexicographically earliest, distinct positive integers, sopf(a(n)+a(n+1)) a cube) is a permutation of the positive integers.
Conventions: offset 1, a(1)=1. The sequence is built greedily: a(n+1) is the least unused positive k with sopf(a(n)+k) a cube. This agrees with the lexicographically earliest sequence as long as the greedy choice never gets stuck. sopf is the sum of the distinct prime factors.
Stated as: a maps {n ≥ 1} bijectively onto {m ≥ 1}.
-/

namespace OMA.S_oeis_a367950

/-- Sum of the distinct prime factors. -/
def sopf (n : ℕ) : ℕ := n.primeFactors.sum id

/-- Greedy construction: list of terms built so far, most recent term first. -/
noncomputable def build : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    sInf {k : ℕ | 0 < k ∧ k ∉ build n ∧ ∃ m : ℕ, sopf ((build n).headD 0 + k) = m ^ 3} :: build n

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := (build (n - 1)).headD 0

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a367950
