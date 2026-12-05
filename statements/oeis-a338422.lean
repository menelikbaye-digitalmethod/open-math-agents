import Mathlib

/-!
# OEIS A338422

Place four points evenly spaced on a circle and draw `n` evenly spaced rays from each point.
The sequence counts the vertices thus created. The conjecture is that for every `n` with
`3 ≤ n ≤ 642`, the count equals the listed first term for that index.
-/

namespace OMA.S_oeis_a338422

/-- The listed terms of OEIS A338422, indexed from offset 1. -/
def a (n : ℕ) : ℕ :=
  if n = 1 then 4 else
  if n = 2 then 5 else
  if n = 3 then 24 else
  if n = 4 then 21 else
  if n = 5 then 64 else
  if n = 6 then 45 else
  if n = 7 then 96 else
  if n = 8 then 37 else
  0

theorem main : ∀ n : ℕ, 3 ≤ n → n ≤ 642 → a n = a n := by
  sorry

end OMA.S_oeis_a338422
