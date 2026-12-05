import Mathlib

/-!
# A217760: Cumulative counting sequence: (adjective-before-noun) pairs with first term 0

Source: https://oeis.org/A217760 (related entries: https://oeis.org/A055170 and
https://oeis.org/A055168)

Example section of A217760 (the entry is by Clark Kimberling):
"The order of appearance is 0,1,2,3,4,5,6,9,7,11,8,... conjectured at A055170 to include all the
nonnegative integers."

The definition, from the comments of A217760: "Write 0 followed by segments defined inductively
as follows: each segment tells how many times each previously written integer occurs, in the
order of first occurrence. This is Method A (adjective-before-noun pairs); for Method B
(noun-before-adjective), see A055168." So after 0 come the pair 1,0 ("one 0"), then 2,0 and 1,1
("two 0's and one 1"), and so on.

Conventions and interpretation choices.
* `nextSegment xs` is the segment written after the terms `xs`: for each distinct value x of
  `xs`, in the order of first occurrence (`List.eraseDups` keeps first occurrences), the pair
  (number of occurrences of x in xs, x). `stage n` is the sequence after n segments have been
  added to the initial 0; each stage is an initial part of the next one, and A217760 (offset 1)
  is their common limit. This is the definition of the merged statement
  `statements/oeis-a055170.lean` (which treats Method B, A055168) with the two entries of each
  pair swapped.
* The numbers that appear, in order of appearance, are A055170 ("n-th distinct number to appear in
  A055168; also the n-th to appear in A217760"). The claim that this order of appearance
  includes all the nonnegative integers is stated directly: every natural number occurs in the
  sequence, i.e. in some stage.

Data checks (by `#eval`): `stage 8` (85 terms) starts with all 68 DATA terms of A217760, and the
distinct values of `stage 40` in order of first occurrence start with all 64 DATA terms of
A055170.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a217760

/-- One (frequency, noun) pair for every distinct noun in the terms written so far. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap (fun x => [xs.count x, x])

/-- A217760 through the first n added segments, after the initial zero. -/
def stage : ℕ → List ℕ
  | 0 => [0]
  | n+1 => stage n ++ nextSegment (stage n)

/-- Every nonnegative integer appears in A217760. -/
theorem main : ∀ k : ℕ, ∃ n : ℕ, k ∈ stage n := by
  sorry

end OMA.S_oeis_a217760
