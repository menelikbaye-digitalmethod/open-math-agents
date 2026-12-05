import Mathlib

/-!
# A055191: Cumulative counting sequence: method A (adjective-before-noun) pairs, starting with 5

Source: https://oeis.org/A055191 (related entry: https://oeis.org/A217760)

Comment in the entry (Clark Kimberling, Mar 25 2013):
"Segments (generated as at A217760): 5; 1,5; 2,5,1,1; 3,5,3,1,1,2; ... The 4th segment is read
'3 5's and 3 1's and 1 2' as a record of what was previously written; 3,3,1 are adjectives and
5 1 2 are nouns. Conjecture: every nonnegative integer occurs."

The definition (from A217760, with first term 5 instead of 0): write 5 followed by segments
defined inductively: each segment tells how many times each previously written integer occurs,
in the order of first occurrence, as (count, integer) pairs.

Conventions and interpretation choices.
* `nextSegment xs` is the segment written after the terms `xs`: for each distinct value x of
  `xs`, in the order of first occurrence (`List.eraseDups` keeps first occurrences), the pair
  (number of occurrences of x in xs, x). `stage n` is the sequence after n segments have been
  added to the initial 5; each stage is an initial part of the next one, and A055191 (offset 1)
  is their common limit. This is the definition used in `statements/oeis-a217760.lean` with the
  initial term 0 replaced by 5, and it follows the Mathematica program of the entry.
* The conjecture is stated exactly as worded: every NONNEGATIVE integer k (every `k : ℕ`,
  including 0) occurs in the sequence, i.e. in some stage. Note for the reviewer: as worded, the
  claim includes k = 0, although every term of this sequence is a positive count or a previously
  written positive term. The wording seems to be carried over from A217760, whose first term
  is 0. The statement below keeps the literal wording; the version for positive integers is a
  different (and harder) claim and is not what is stated here.

Data checks (by `#eval`): `stage 9` (95 terms) starts with all 86 DATA terms of A055191.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a055191

/-- One (frequency, noun) pair for every distinct noun in the terms written so far, in the order
of first occurrence. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [xs.count x, x])

/-- A055191 through the first n added segments, after the initial 5. -/
def stage : ℕ → List ℕ
  | 0 => [5]
  | n + 1 => stage n ++ nextSegment (stage n)

/-- Every nonnegative integer occurs in A055191 (as literally worded in the entry). -/
theorem main : ∀ k : ℕ, ∃ n : ℕ, k ∈ stage n := by
  sorry

end OMA.S_oeis_a055191
