import Mathlib

/-!
# Question about Ext¹ in local commutative algebras

Source: https://mathoverflow.net/questions/250396
Credit: @marcusbuffett

Use the dual numbers over ℚ and the residue module ℚ. In degree one,
bimodule self-extensions of a commutative algebra are represented by
derivations. Tensoring the extension from a derivation D with the residue
module gives the triangular action with off-diagonal term the residue
of D(a). Every such residue vanishes here, so all induced extensions
split, even though the source has a nonzero derivation.
-/

namespace OMA.S_mo_250396

abbrev A := DualNumber ℚ

local instance : Algebra A ℚ := TrivSqZeroExt.algebraBase ℚ ℚ

theorem main : IsLocalRing A ∧ FiniteDimensional ℚ A ∧ Module.Injective A A ∧
    ¬ IsSemisimpleRing A ∧ Module.Finite A ℚ ∧ ¬ Module.Projective A ℚ ∧
    (∃ d : Derivation ℚ A A, d ≠ 0) ∧
    ∀ (d : Derivation ℚ A A) (a : A), (d a).fst = 0 := by
  sorry

end OMA.S_mo_250396
