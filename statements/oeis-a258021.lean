import Mathlib

/-!
# A258021: Eventual fixed point of map x -> floor(tan(x)) when starting the iteration with the initial value x = n.

Source: https://oeis.org/A258021
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A258021 (V.J. Pohjola & Antti Karttunen, May 24 2015),
second comment: Pohjola conjectures that no other numbers than 0 and 1 will ever occur in this
sequence.

Conventions:
* The sequence has offset 0 (data 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, ...).
* The map is f(x) = floor(tan(x)) on the integers (`Int.floor` of `Real.tan`, x in radians);
  intermediate values may be negative. a(n) is the eventual fixed point of the iteration started
  at n >= 0 (the offset), i.e. a value c with f^[m](n) = c for all large m. The conjecture says
  that any such c is 0 or 1.
-/

namespace OMA.S_oeis_a258021

/-- The map x -> floor(tan(x)) on the integers. -/
noncomputable def f (x : ℤ) : ℤ := ⌊Real.tan x⌋

/-- The conjecture recorded in A258021. -/
theorem main : ∀ n : ℕ, ∀ c : ℤ, (∃ N : ℕ, ∀ m : ℕ, N ≤ m → f^[m] n = c) → c = 0 ∨ c = 1 := by
  sorry

end OMA.S_oeis_a258021
