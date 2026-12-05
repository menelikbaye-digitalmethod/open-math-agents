import Mathlib

/-!
# A055176: n-th distinct number to appear in A055174; also the n-th to appear in A055190.

Source: https://oeis.org/A055176
Credit: @jsnider3

Formalizes the conjecture recorded in A055176: this sequence is a permutation of the positive integers.

Conventions:
* Segments are generated as at A055168, with first term 2: each new segment lists every integer
  written so far, in order of first occurrence, each followed by the number of times it has been
  written before this segment (noun before adjective). `stage n` is the first term followed by the
  first n segments: 2; 2,1; 2,2,1,1; 2,4,1,3; 2,5,1,4,4,1,3,1; 2,6,1,7,4,3,3,2,5,1; ...
* A055176 has offset 1: a(n) is the n-th distinct number to appear, i.e. the entry at zero-based
  position n - 1 of the list of distinct terms in order of first occurrence. Each stage is a prefix
  of the next, so that entry is the same in every stage that has at least n distinct terms; `a n`
  reads it in the first such stage. Such a stage exists, because the number of times 2 has been
  written grows with every segment and is written each time, so the prefixes contain unboundedly
  many distinct terms. This reproduces the listed data.
* Every term is positive and the entries of a first-occurrence list are distinct, so the conjecture
  is equivalent to the conjecture recorded in A055174 that every positive integer occurs. It is stated
  as written: a maps the positive integers bijectively onto the positive integers.
-/

namespace OMA.S_oeis_a055176

/-- The next segment: each integer written so far, in order of first occurrence, followed by the
number of times it has been written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [x, xs.count x])

/-- The first term followed by the first n segments. -/
def stage : ℕ → List ℕ
  | 0 => [2]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- A055176 (offset 1): the n-th distinct number to appear. -/
noncomputable def a (n : ℕ) : ℕ :=
  (stage (sInf {k : ℕ | n - 1 < (stage k).eraseDups.length})).eraseDups.getD (n - 1) 0

/-- The conjecture recorded in A055176. -/
theorem main : Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

end OMA.S_oeis_a055176
