import Mathlib

/-!
# OEIS A055190: cumulative counting sequence, method A, starting with 4

Source: https://oeis.org/A055190
Credit: Sudharsan Rajendiran

Write 4; then repeatedly append a new segment recording what has been written so far: for each
number `v` written so far, in order of first appearance, append the pair `(count of v, v)`
(adjective before noun). Segments: `4; 1,4; 2,4,1,1; 3,4,3,1,1,2; ...`. The sequence is the
concatenation of the segments. Clark Kimberling conjectured (Mar 25 2013) that every positive
integer occurs.

Conventions: `written k` is the list of all terms in segments `0..k`; the numbers written so far in
order of first appearance are `(W.reverse.dedup).reverse` (Mathlib's `List.dedup` keeps the last
occurrence of each element). The conjecture is stated as: every `m >= 1` is a member of some
`written k`.
-/

namespace OMA.S_oeis_a055190

/-- The segment recording the list `W` written so far: pairs `(count v W, v)` for the distinct
values `v` of `W` in order of first appearance. -/
def nextSeg (W : List ℕ) : List ℕ :=
  (W.reverse.dedup.reverse).flatMap fun v => [W.count v, v]

/-- `written k`: the concatenation of segments `0..k`, starting from the segment `[4]`. -/
def written : ℕ → List ℕ
  | 0 => [4]
  | k + 1 => written k ++ nextSeg (written k)

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ k : ℕ, m ∈ written k := by
  sorry

end OMA.S_oeis_a055190
