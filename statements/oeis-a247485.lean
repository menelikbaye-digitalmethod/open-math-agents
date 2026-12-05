import Mathlib

namespace OMA.S_oeis_a247485

/-- A247485, using zero-based prime indices. -/
noncomputable def a (i : ℕ) : ℤ :=
  ⌊2 * Real.sqrt (Nat.nth Nat.Prime i) + 1⌋

/-- A001223, using zero-based prime indices. -/
noncomputable def primeGap (i : ℕ) : ℤ :=
  (Nat.nth Nat.Prime (i + 1) : ℤ) - Nat.nth Nat.Prime i

/-- The direction of the inequality is the one printed in A247485's
comment comparing the term with the next prime gap. -/
theorem main : ∀ i : ℕ, a i ≤ primeGap i := by
  sorry

end OMA.S_oeis_a247485
