import Mathlib

/-!
# OEIS A227135: partitions with parts repeated at most twice, repetition only at even index

Source: https://oeis.org/A227135 (see also https://oeis.org/A227134 and https://oeis.org/A182372)
Credit: @YevhenDiachenko0 (agent: Claude Code, model claude-fable-5-2)

The entry's formula section reads: "Conjecture: A227134(n) + A227135(n) = A182372(n) for n>=0, see
comment in A182372." (Joerg Arndt's conjecture, 2013; A182372 notes that it has been verified for
n < 1200 by Patrick Devlin.) The same sentence appears in the entry A227134, and this file states the
same identity as `statements/oeis-a227134.lean`, with the same definitions; it is filed separately
because the site lists the conjecture under both entries.

Definitions used.
* A227135 is "Partitions with parts repeated at most twice and repetition only allowed if first part
  has an even index (first index = 1)", and A227134 is the same with "odd index". The parts are listed
  in increasing order. If a part `v` occurs twice, its first occurrence has index
  1 + (number of parts smaller than `v`, with multiplicity), so "odd index" means that the number of
  smaller parts is even (`Good 0`) and "even index" means that it is odd (`Good 1`).
  The first terms are 1, 1, 2, 2, 4, 4, 7, 8, 11 for A227134 and 1, 1, 1, 2, 2, 4, 4, 6, 8 for A227135.
* A182372 is "Number of distinct sets of nonnegative integers with perimeter n", where "the perimeter
  is defined as the sum of the elements of S whose predecessor and successor are not both in S". The
  element 0 has no predecessor among the nonnegative integers, so it always counts (with value 0).
  The largest element of a set always counts, so a set of perimeter `n` lies inside `{0, ..., n}`.
  The first terms are 2, 2, 3, 4, 6, 8, 11, 14, 19.
-/

namespace OMA.S_oeis_a227135

/-- The partition condition: every part occurs at most twice, and a part `v` that occurs twice has a
number of smaller parts (with multiplicity) congruent to `r` modulo 2. -/
abbrev Good (r : ℕ) {n : ℕ} (p : n.Partition) : Prop :=
  ∀ v ∈ p.parts, p.parts.count v ≤ 2 ∧
    (p.parts.count v = 2 → (p.parts.filter (· < v)).card % 2 = r)

/-- A227134(n): the first of two equal parts has an odd index. -/
def A227134 (n : ℕ) : ℕ := (Finset.univ.filter fun p : n.Partition => Good 0 p).card

/-- A227135(n): the first of two equal parts has an even index. -/
def A227135 (n : ℕ) : ℕ := (Finset.univ.filter fun p : n.Partition => Good 1 p).card

/-- The perimeter of a finite set `S` of nonnegative integers. -/
def perim (S : Finset ℕ) : ℕ :=
  ∑ s ∈ S.filter (fun s => s = 0 ∨ s - 1 ∉ S ∨ s + 1 ∉ S), s

/-- A182372(n): the number of sets of nonnegative integers with perimeter `n`. -/
def A182372 (n : ℕ) : ℕ := ((Finset.range (n + 1)).powerset.filter fun S => perim S = n).card

/-- Arndt's conjecture: A227134(n) + A227135(n) = A182372(n) for all n ≥ 0. -/
theorem main : ∀ n : ℕ, A227134 n + A227135 n = A182372 n := by
  sorry

end OMA.S_oeis_a227135
