import Mathlib

/-! Source: https://mathoverflow.net/questions/237035 -/

namespace OMA.S_mo_237035

/-- A sufficient condition for the center to be a principal ideal domain:
the torsion-free abelian group has rank one, modeled as a nonzero additive
subgroup of the rationals. No finite generation is needed. -/
theorem main :
    ∀ a : AddSubgroup ℚ, a ≠ ⊥ →
      let center := Subring.center (AddMonoid.End a)
      IsDomain center ∧ IsPrincipalIdealRing center := by sorry

end OMA.S_mo_237035
