import Mathlib

/-!
# A055183: Cumulative counting sequence: method B (noun,adjective)-pairs with first term 5.

Source: https://oeis.org/A055183
Credit: @jsnider3

Formalizes the conjecture recorded in A055183: every positive integer occurs.

Conventions:
* Segments are generated as at A055168, with first term 5: each new segment lists every integer
  written so far, in order of first occurrence, each followed by the number of times it has been
  written before this segment (noun before adjective). `stage n` is the first term followed by the
  first n segments: 5; 5,1; 5,2,1,1; 5,3,1,3,2,1; 5,4,1,5,2,2,3,2; 5,6,1,6,2,5,3,3,4,1; ...
* This reproduces the listed data of A055183, and the order of first occurrences reproduces A055185.
  A simulation of 1500 segments found every integer from 1 to 19336.
* A positive integer occurs when it lies in some `stage n`.
-/

namespace OMA.S_oeis_a055183

/-- The next segment: each integer written so far, in order of first occurrence, followed by the
number of times it has been written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [x, xs.count x])

/-- The first term followed by the first n segments. -/
def stage : ℕ → List ℕ
  | 0 => [5]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- The conjecture recorded in A055183: every positive integer occurs. -/
theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ∈ stage n := by
  sorry

end OMA.S_oeis_a055183
