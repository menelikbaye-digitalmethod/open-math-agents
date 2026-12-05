import Mathlib

/-!
The question asks for geometric consequences of the generalized continuum hypothesis, which says
2^κ = κ⁺ for every infinite cardinal κ. This file states the theorem GCH sharpens, Cantor's theorem:
κ < 2^κ for every cardinal κ.

Source: https://mathoverflow.net/questions/383052
-/

namespace OMA.S_mo_383052

/-- Cantor's theorem for cardinals. -/
theorem main : ∀ c : Cardinal.{0}, c < 2 ^ c := by
  sorry

end OMA.S_mo_383052
