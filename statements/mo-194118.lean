import Mathlib

/-!
# First decimals of $\sqrt{n!}$

Source: https://mathoverflow.net/questions/194118

Credit: @max-otc

The claim: the supremum over n ∈ ℕ of the fractional part of √(n!) equals 1.
Here E(x) is the integer part, so √(n!) - E(√(n!)) is `Int.fract (√(n!))`.
Conventions: n ranges over all natural numbers (including 0, where n! = 1). The supremum is taken in ℝ.
-/

namespace OMA.S_mo_194118

/-- The fractional part of √(n!), that is √(n!) minus its integer part. -/
noncomputable def fracSqrtFact (n : ℕ) : ℝ :=
  Real.sqrt (n.factorial : ℝ) - (⌊Real.sqrt (n.factorial : ℝ)⌋ : ℝ)

theorem main : sSup (Set.range fracSqrtFact) = 1 := by
  sorry

end OMA.S_mo_194118
