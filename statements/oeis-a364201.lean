import Mathlib

/-!
# OEIS A364201: distinct sequence whose partial sums in binary occur in the binary concatenation

Source: https://oeis.org/A364201
Credit: Sudharsan Rajendiran

A364201 is the lexicographically earliest sequence of distinct positive integers such that the
sum of all terms a(1), ..., a(n) written in binary is a substring of the concatenation of the
binary representations of a(1), ..., a(n) (offset 1). The entry conjectures that all positive
integers eventually appear; with distinctness this says that the sequence is a permutation of the
positive integers, which is how we state it.

Conventions: the binary representation of t is bin t = (Nat.digits 2 t).reverse (most significant
bit first, no leading zeros); the concatenation of a list L is L.flatMap bin, and substring means
contiguous sublist (List.IsInfix). Lexicographic minimality is the greedy rule: a(n+1) is the least
positive m not among a(1), ..., a(n) such that bin (a(1) + ... + a(n) + m) is an infix of the
concatenation of a(1), ..., a(n), m. The list terms k holds a(1), ..., a(k) in order, and a n reads
position n - 1 of terms n (a 0 = 0 is junk). We checked the definition against the first 1500 terms
of the b-file.
-/

namespace OMA.S_oeis_a364201

/-- Binary representation of t, most significant bit first. -/
def bin (t : ℕ) : List ℕ := (Nat.digits 2 t).reverse

/-- The greedy next term after the list L = [a(1), ..., a(n)]. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ List.IsInfix (bin (L.sum + m)) ((L ++ [m]).flatMap bin)}

/-- terms k = [a(1), ..., a(k)]. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 => terms k ++ [next (terms k)]

/-- A364201(n) for n ≥ 1 (a 0 = 0 is junk). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getD (n - 1) 0

/-- Conjecture: every positive integer appears, i.e. A364201 is a permutation of the positive
integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a364201
