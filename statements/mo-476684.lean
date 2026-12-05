import Mathlib

/-!
The question asks for a Stone-Weierstrass theorem for topological fields. This file states the
classical real case it would extend, the Weierstrass approximation theorem: the polynomial
functions are dense in the continuous real functions on [a, b].

Source: https://mathoverflow.net/questions/476684
-/

namespace OMA.S_mo_476684

/-- Weierstrass approximation: polynomial functions are dense in C([a, b], ℝ). -/
theorem main : ∀ a b : ℝ, (polynomialFunctions (Set.Icc a b)).topologicalClosure = ⊤ := by
  sorry

end OMA.S_mo_476684
