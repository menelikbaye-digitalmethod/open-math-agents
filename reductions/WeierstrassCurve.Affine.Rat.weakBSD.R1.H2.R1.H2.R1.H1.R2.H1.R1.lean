import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2

/-! Separate Kummer lifting from finiteness of the locally trivial division cocycles. -/

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H1.R2.H1
-- Credit: @theopavlove

open ContinuousCohomology

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1

/-- Lift a class killed by p to a cocycle killed by p, as in the Kummer sequence. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    ∀ x : E.tateShafarevich, p • x = 0 →
      ∃ z : cocycles E.galoisRepresentation 1, p • z = 0 ∧ π E.galoisRepresentation 1 z = x.val

/-- Finiteness before taking the quotient: the torsion-valued cocycles whose
images are trivial at each place. This is the ramification-counting input. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (p : ℕ), p.Prime →
    Finite {z : cocycles E.galoisRepresentation 1 // p • z = 0 ∧
      π E.galoisRepresentation 1 z ∈ E.tateShafarevich}

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2.H1 := by
  intro hlift hfin E _ p hp
  let C := {z : cocycles E.galoisRepresentation 1 // p • z = 0 ∧
    π E.galoisRepresentation 1 z ∈ E.tateShafarevich}
  haveI : Finite C := hfin E p hp
  let f (z : C) : {x : E.tateShafarevich // p • x = 0} :=
    ⟨⟨π E.galoisRepresentation 1 z.val, z.property.2⟩, by
      apply Subtype.ext
      change p • π E.galoisRepresentation 1 z.val = 0
      rw [← map_nsmul, z.property.1, map_zero]⟩
  apply Finite.of_surjective f
  intro x
  obtain ⟨z, hz, heq⟩ := hlift E p hp x.val x.property
  refine ⟨⟨z, hz, heq.symm ▸ x.val.property⟩, ?_⟩
  exact Subtype.ext (Subtype.ext heq)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H1_R1
