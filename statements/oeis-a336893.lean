import Mathlib

/-!
# OEIS A336893: permutation conjecture

Source: https://oeis.org/A336893

Credit: @max-otc

Claim: the lexicographically earliest sequence of distinct positive integers such that, for every n, the digit sum of the first n terms is coprime to their concatenation, is a permutation of the positive integers.
Conventions: offset 1. The sequence is built greedily: a(n) is the least positive integer not among the earlier terms satisfying the coprimality condition. The OEIS comment (Hasler) shows a next term always exists, so greedy gives the lexicographically earliest sequence.
The value a 0 is a junk value and is not constrained.
-/

namespace OMA.S_oeis_a336893

/-- Sum of the decimal digits of all numbers in the list. -/
def digSum (l : List ℕ) : ℕ := (l.map fun t => (Nat.digits 10 t).sum).sum

/-- Decimal concatenation of the numbers in the list, in order. -/
def cat (l : List ℕ) : ℕ :=
  l.foldl (fun acc t => acc * 10 ^ (Nat.digits 10 t).length + t) 0

/-- Least positive integer not in `l` such that appending it gives digit sum coprime to the concatenation. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧ Nat.Coprime (digSum (l ++ [k])) (cat (l ++ [k]))}

/-- The list of the first n terms. -/
noncomputable def L : ℕ → List ℕ
  | 0 => []
  | n + 1 => L n ++ [next (L n)]

/-- The sequence A336893, with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := next (L (n - 1))

theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a336893
