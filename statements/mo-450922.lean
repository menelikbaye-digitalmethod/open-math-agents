import Mathlib

/-!
The question relates weight diagrams of representations of sl(3, ℂ) to Catalan-like lattice paths.
This file states the closed form of the Catalan numbers those paths generalize:
catalan n = (2n choose n) / (n + 1).

Source: https://mathoverflow.net/questions/450922
-/

namespace OMA.S_mo_450922

/-- The Catalan numbers are the central binomial coefficients divided by n + 1. -/
theorem main : ∀ n : ℕ, catalan n = n.centralBinom / (n + 1) := by
  sorry

end OMA.S_mo_450922
