import Mathlib

/-!
The question asks how the roots of a complex polynomial move, braid-like, as its coefficients vary.
This file states the theorem that the roots exist at all, the fundamental theorem of algebra: every
complex polynomial of positive degree has a complex root.

Source: https://mathoverflow.net/questions/100776
-/

namespace OMA.S_mo_100776

/-- The fundamental theorem of algebra. -/
theorem main : ∀ f : Polynomial ℂ, 0 < f.degree → ∃ z : ℂ, f.IsRoot z := by
  sorry

end OMA.S_mo_100776
