import Mathlib

/-!
# The fundamental theorem of algebra

The question asks for a proof of the fundamental theorem of algebra through multiple integrals over the
multiplication map of polynomials. Formalized here: the theorem itself: every complex polynomial of
positive degree has a root.

Source: https://mathoverflow.net/questions/382452
-/

namespace OMA.S_mo_382452

theorem main : ∀ p : Polynomial ℂ, 0 < p.degree → ∃ z : ℂ, p.IsRoot z := by
  sorry

end OMA.S_mo_382452
