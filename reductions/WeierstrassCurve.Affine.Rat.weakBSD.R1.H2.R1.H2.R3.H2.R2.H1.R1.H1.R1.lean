import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1
import Mathlib

open ContinuousCohomology WeierstrassCurve WeierstrassCurve.Affine CategoryTheory NumberField
  IsDedekindDomain TopRep ContRepresentation
open scoped Classical


namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1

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
    ∀ x, (ContinuousCohomology.map φ F 1).hom x = 0 → Module.finrank ℚ K • x = 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1.H1 := by
  intro hloc htransfer E _ K _ _ alg _
  have halg : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  obtain ⟨F, hb, hm⟩ := hloc K E
  let r := ((ContinuousCohomology.map φ F 1).hom.toAddMonoidHom.comp E.tateShafarevich.subtype).codRestrict _ hm
  refine ⟨r, ?_⟩
  intro x hx
  exact Subtype.ext (htransfer K E F hb x.val (Subtype.ext_iff.1 hx))

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R2_H1_R1_H1_R1
