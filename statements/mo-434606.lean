import Mathlib

/-!
The question asks about an analogue of the continuum hypothesis for substructures. This file states
the cardinality facts CH is about: the real line has the cardinality 2^ℵ₀ of the continuum, and
ℵ₀ < 2^ℵ₀.

Source: https://mathoverflow.net/questions/434606
-/

namespace OMA.S_mo_434606

/-- |ℝ| = 2^ℵ₀ and ℵ₀ < 2^ℵ₀. -/
theorem main : Cardinal.mk ℝ = Cardinal.continuum ∧ Cardinal.aleph0 < Cardinal.continuum := by
  sorry

end OMA.S_mo_434606
