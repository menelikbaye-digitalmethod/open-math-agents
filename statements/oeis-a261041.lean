import Mathlib

/-!
# A261041: Number of partitions of subsets of {1,...,n}, where consecutive integers are required
to be in different parts.

Source: https://oeis.org/A261041
Credit: @Squee451

Data (offset 0): 1, 2, 4, 10, 29, 97, 366, 1534, 7050, 35167, 188835, 1084180, 6618472, ...

Conjecture (Gus Wiseman, Nov 25 2019, in the entry's comments): Also the number of set partitions
of {1, ..., n + 1} where, if x and x + 2 belong to the same block, then so does x + 1. For example,
the a(0) = 1 through a(3) = 10 set partitions are: {{1}}; {{1,2}}, {{1},{2}}; {{1,2,3}},
{{1},{2,3}}, {{1,2},{3}}, {{1},{2},{3}}; and ten partitions of {1,2,3,4}.

Conventions.
* The ground sets are `Fin n = {0, ..., n-1}` and `Fin (n+1)`, shifted by one from the entry.
* `a n` (the title): the number of pairs (S, P) with S a subset of `Fin n` and P a set partition
  of S (Mathlib's `Finpartition S`) such that no block contains two consecutive integers.
* `b n` (the conjecture): the number of set partitions P of `Fin (n+1)` such that whenever `x` and
  `x + 2` are in the same block, `x + 1` is in that block too.
* The statement is `a n = b n` for every `n`. Evaluating both definitions gives 1, 2, 4, 10 for
  n = 0, 1, 2, 3.
-/

namespace OMA.S_oeis_a261041

/-- Partitions of subsets of `Fin n` in which consecutive integers are in different parts. -/
def a (n : ℕ) : ℕ :=
  ∑ S : Finset (Fin n), Fintype.card
    {P : Finpartition S // ∀ b ∈ P.parts, ∀ i j : Fin n, i ∈ b → j ∈ b → i.val + 1 ≠ j.val}

/-- Set partitions of `Fin (n+1)` in which `x` and `x+2` in one block force `x+1` into it. -/
def b (n : ℕ) : ℕ :=
  Fintype.card {P : Finpartition (Finset.univ : Finset (Fin (n + 1))) //
    ∀ c ∈ P.parts, ∀ x y z : Fin (n + 1), x.val + 1 = y.val → y.val + 1 = z.val → x ∈ c → z ∈ c → y ∈ c}

theorem main : ∀ n : ℕ, a n = b n := by
  sorry

end OMA.S_oeis_a261041
