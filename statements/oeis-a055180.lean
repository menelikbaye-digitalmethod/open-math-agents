import Mathlib

/-!
# A055180: Cumulative counting sequence: method B (noun,adjective)-pairs with first term 4.

Source: https://oeis.org/A055180
Credit: @jsnider3

Formalizes the conjecture recorded in A055180: every positive integer occurs.

Conventions:
* Segments are generated as at A055168, with first term 4: each new segment lists every integer
  written so far, in order of first occurrence, each followed by the number of times it has been
  written before this segment (noun before adjective). `stage n` is the first term followed by the
  first n segments: 4; 4,1; 4,2,1,1; 4,3,1,3,2,1; 4,4,1,5,2,2,3,2; 4,6,1,6,2,5,3,3,5,1; ...
* This reproduces the listed data of A055180, and the order of first occurrences reproduces A055182.
  A simulation of 1500 segments found every integer from 1 to 18541.
* A positive integer occurs when it lies in some `stage n`.
-/

namespace OMA.S_oeis_a055180

/-- The next segment: each integer written so far, in order of first occurrence, followed by the
number of times it has been written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [x, xs.count x])

/-- The first term followed by the first n segments. -/
def stage : ℕ → List ℕ
  | 0 => [4]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- The conjecture recorded in A055180: every positive integer occurs. -/
theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, m ∈ stage n := by
  sorry

end OMA.S_oeis_a055180
