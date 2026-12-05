import Mathlib

namespace OMA.S_oeis_a055189

/-- A segment records each previously written number, in order of first
appearance, preceded by its count in the cumulative prefix. -/
def nextSegment (xs : List ℕ) : List ℕ :=
  xs.eraseDups.flatMap fun x => [xs.count x, x]

/-- The written prefix after appending the given number of segments to the seed. -/
def written : ℕ → List ℕ
  | 0 => [3]
  | n + 1 => written n ++ nextSegment (written n)

/-- OEIS A055189 conjectures that every nonnegative integer occurs. -/
theorem main : ∀ x : ℕ, ∃ n : ℕ, x ∈ written n := by
  sorry

end OMA.S_oeis_a055189
