import Mathlib

/-!
# A055182: n-th distinct number to appear in A055174.; also the n-th to appear in A055192.

Source: https://oeis.org/A055182
Credit: @jsnider3

Formalizes the conjecture recorded in A055182: this sequence is a permutation of the positive integers.

Conventions:
* Segments are generated as at A055168, with first term 4: each new segment lists every integer
  written so far, in order of first occurrence, each followed by the number of times it has been
  written before this segment (noun before adjective). `stage n` is the first term followed by the
  first n segments: 4; 4,1; 4,2,1,1; 4,3,1,3,2,1; 4,4,1,5,2,2,3,2; 4,6,1,6,2,5,3,3,5,1; ...
* The name refers to A055174, but the data (4, 1, 2, 3, 5, 6, ...) are the first occurrences in
  A055180, the sequence with first term 4, and that is the sequence used here.
* A055182 has offset 1: a(n) is the n-th distinct number to appear, i.e. the entry at zero-based
  position n - 1 of the list of distinct terms in order of first occurrence. Each stage is a prefix
  of the next, so that entry is the same in every stage that has at least n distinct terms; `a n`
  reads it in the first such stage. Such a stage exists, because the number of times 4 has been
  written grows with every segment and is written each time, so the prefixes contain unboundedly
  many distinct terms. This reproduces the listed data.
* Every term is positive and the entries of a first-occurrence list are distinct, so the conjecture
  is equivalent to the conjecture recorded in A055180 that every positive integer occurs. It is stated
  as written: a maps the positive integers bijectively onto the positive integers.
-/

namespace OMA.S_oeis_a055182

/-- The next segment: each integer written so far, in order of first occurrence, followed by the
number of times it has been written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [x, xs.count x])

/-- The first term followed by the first n segments. -/
def stage : ℕ → List ℕ
  | 0 => [4]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- A055182 (offset 1): the n-th distinct number to appear. -/
noncomputable def a (n : ℕ) : ℕ :=
  (stage (sInf {k : ℕ | n - 1 < (stage k).eraseDups.length})).eraseDups.getD (n - 1) 0

/-- The conjecture recorded in A055182. -/
theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a055182
