import Mathlib

/-!
# Multisets of Hamming distances for a tour of all subsets
Subsets of {1,...,n} are encoded by the numbers 0, ..., 2^n - 1 in binary. An ordering
of all subsets gives the multiset of Hamming distances of consecutive entries (2^n - 1
distances). The question asks which multisets occur, and states for n = 3 that the
minimum-change Gray code gives {1,1,1,1,1,1,1}, that {2,2,2,2,2,2,2} is impossible,
that {1,1,1,3,3,3,3} is possible and that {1,1,3,3,3,3,3} is not.

This file formalizes only these four explicit claims for n = 3. The general question
(which multisets are possible) is not formalized.

Source: https://mathoverflow.net/questions/430023

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_430023

/-- Hamming distance of two `n`-bit numbers. -/
def ham (n a b : ℕ) : ℕ := ((List.range n).filter fun i => a.testBit i != b.testBit i).length

/-- The distances between consecutive entries of a list. -/
def dists (n : ℕ) (l : List ℕ) : List ℕ := (l.zip l.tail).map fun p => ham n p.1 p.2

/-- `M` (as a list, up to permutation, i.e. a multiset) is the multiset of consecutive Hamming
distances of some ordering of all `2^n` subsets. -/
def Possible (n : ℕ) (M : List ℕ) : Prop :=
  ∃ l ∈ (List.range (2 ^ n)).permutations', (dists n l).Perm M

theorem main :
    Possible 3 [1, 1, 1, 1, 1, 1, 1] ∧ ¬ Possible 3 [2, 2, 2, 2, 2, 2, 2] ∧
    Possible 3 [1, 1, 1, 3, 3, 3, 3] ∧ ¬ Possible 3 [1, 1, 3, 3, 3, 3, 3] := by sorry

end OMA.S_mo_430023
