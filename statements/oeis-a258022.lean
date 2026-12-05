import Mathlib

/-!
# A258022: Nonnegative integers n with property that when starting from x=n, the map x -> floor(tan(x)) reaches [the fixed point] 0 (or any other integer less than 1 if such negative fixed points exist).

Source: https://oeis.org/A258022
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A258022 (V.J. Pohjola & Antti Karttunen, May 24 2015),
last comment: V.J. Pohjola conjectures that the only fixed points of function k -> floor(tan(k))
are 0 and 1.

Conventions:
* The sequence has offset 1 (data 0, 2, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, ...).
* k ranges over the integers (the map sends integers to integers, possibly negative, as the
  definition anticipates), tan is `Real.tan` with k in radians, and floor is `Int.floor`.
-/

namespace OMA.S_oeis_a258022

/-- The conjecture recorded in A258022. -/
theorem main : ∀ k : ℤ, ⌊Real.tan k⌋ = k → k = 0 ∨ k = 1 := by
  sorry

end OMA.S_oeis_a258022
