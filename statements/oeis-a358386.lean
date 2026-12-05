import Mathlib

/-!
# OEIS A358386: distinct values of A030717 in order of appearance

Source: https://oeis.org/A358386
Credit: Sudharsan Rajendiran

A030717 is the first list in the following procedure: starting with the list `[1]`, repeatedly
append to it the frequencies, in the current list, of its distinct values taken in ascending order.
A358386 lists the distinct values of A030717 in order of appearance. The OEIS entry conjectures that
41 is not a term (nowhere among the first `3 * 10^5` terms of A030717 does 41 appear). We state:
41 occurs in no stage of the list.

Conventions: `stage 0 = [1]` and `stage (k+1) = stage k ++ L`, where `L` lists `count i (stage k)`
for the distinct values `i` of `stage k` in ascending order (`List.dedup` then
`List.insertionSort`). Each stage is a prefix of the next, and A030717 is the limit; so 41 is a term
of A358386 iff it belongs to some stage.
-/

namespace OMA.S_oeis_a358386

/-- The list after `k` stages of the procedure. -/
def stage : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => stage k ++ ((stage k).dedup.insertionSort (· ≤ ·)).map fun i => (stage k).count i

theorem main : ∀ k : ℕ, 41 ∉ stage k := by
  sorry

end OMA.S_oeis_a358386
