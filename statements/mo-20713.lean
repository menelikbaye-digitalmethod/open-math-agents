import Mathlib

namespace OMA.S_mo_20713

abbrev R := MvPolynomial (Fin 2) ℚ
abbrev PowerSeriesRing := MvPowerSeries (Fin 2) ℚ

/-- Products of homogeneous polynomials of degree exactly one. -/
noncomputable def S : Submonoid R :=
  Submonoid.closure {p : R | p ≠ 0 ∧ p.IsHomogeneous 1}

/-- The image of the denominators in the formal power series ring. -/
noncomputable def denominators : Submonoid PowerSeriesRing :=
  S.map MvPolynomial.coeToMvPowerSeries.ringHom.toMonoidHom

abbrev Localized := Localization denominators

noncomputable def polyMap : R →+* Localized :=
  (algebraMap PowerSeriesRing Localized).comp MvPolynomial.coeToMvPowerSeries.ringHom

/-- The additive subgroup of rational constants in the localization. -/
noncomputable def constants : AddSubgroup Localized :=
  (polyMap.comp MvPolynomial.C).toAddMonoidHom.range

abbrev ModConstants := Localized ⧸ constants

/-- Does the additive quotient by the constants admit a module structure
for which the canonical quotient map is linear? -/
theorem main :
    ∃ m : Module R ModConstants, letI := m
      ∀ (p : R) (z : Localized),
        QuotientAddGroup.mk' constants (polyMap p * z) =
          p • QuotientAddGroup.mk' constants z := by sorry

end OMA.S_mo_20713
