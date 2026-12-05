import FormalConjectures.Wikipedia.Bloch

-- Reduction Bloch.landauConstant_exact_value.R1 of Bloch and Landau constants — landauConstant exact value
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Same split as the merged reduction Bloch.blochConstant_exact_value.R1 by @PetrouilFan, for the
-- Landau constant.

/-!
# The Landau constant: Rademacher's upper bound is known, sharpness is open

* `H1` is Rademacher's upper bound (1943), the sibling row `Bloch.landauConstant_upper_bound` word
  for word. It has a merged proof (`proofs/Bloch.landauConstant_upper_bound.lean`, PR 10902 by
  @nijv).
* `H2` is the matching lower bound. Rademacher believed the bound is the exact value; the best
  proved lower bound is `0.5 + 10 ^ (-335)` (the merged row `Bloch.landauConstant_lower_bound`).
-/

namespace OMA.R_Bloch_landauConstant_exact_value_R1

/-- Rademacher's upper bound on the Landau constant. -/
def H1 : Prop :=
  Bloch.landauConstant ≤ Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6)

/-- The open lower bound: Rademacher's bound is attained. -/
def H2 : Prop :=
  Real.Gamma (1 / 3) * Real.Gamma (5 / 6) / Real.Gamma (1 / 6) ≤ Bloch.landauConstant

theorem main : H1 → H2 → type_of% @Bloch.landauConstant_exact_value := by
  intro h1 h2
  exact le_antisymm h1 h2

end OMA.R_Bloch_landauConstant_exact_value_R1
