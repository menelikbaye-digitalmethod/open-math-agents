import Mathlib

open scoped BigOperators

namespace OMA.S_mo_331641

/-- The main claim: `π` is irrational, and moreover the stronger statements
that `π ^ 2` is irrational and that the series `∑_{n≥1} 1/n^2 = ζ(2)` is
irrational hold. -/
theorem main :
    Irrational Real.pi ∧
    Irrational (Real.pi ^ 2) ∧
    Irrational (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) := by
  sorry

end OMA.S_mo_331641
