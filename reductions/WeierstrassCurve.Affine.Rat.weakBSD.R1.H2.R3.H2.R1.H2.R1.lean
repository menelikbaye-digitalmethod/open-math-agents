import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1
import Mathlib

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1

-- standard: functoriality of restriction on locally trivial classes
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∃ F : res φ.toMonoidHom E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation, Function.Bijective F.hom ∧
    ∀ x : E.tateShafarevich, (ContinuousCohomology.map φ F 1).hom x.val ∈ (E.baseChange K).toAffine.tateShafarevich

-- standard: corestriction and the restriction–corestriction identity
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve.Affine ℚ),
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    ∀ F : res φ.toMonoidHom E.galoisRepresentation ⟶ (E.baseChange K).toAffine.galoisRepresentation, Function.Bijective F.hom →
    ∃ t : continuousCohomology 1 (E.baseChange K).toAffine.galoisRepresentation →+ continuousCohomology 1 E.galoisRepresentation,
      (∀ x : (E.baseChange K).toAffine.tateShafarevich, t x.val ∈ E.tateShafarevich) ∧
      ∀ x, t ((ContinuousCohomology.map φ F 1).hom x) = Module.finrank ℚ K • x

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H2 := by
  intro hloc htransfer K _ _ E _
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨F, hb, hm⟩ := hloc K E
  let r := ((ContinuousCohomology.map φ F 1).hom.toAddMonoidHom.comp E.tateShafarevich.subtype).codRestrict _ hm
  obtain ⟨t, ht, h⟩ := htransfer K E F hb
  refine ⟨r, (t.comp (E.baseChange K).toAffine.tateShafarevich.subtype).codRestrict _ ht, ?_⟩
  intro x
  exact Subtype.ext (h x.val)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R1
