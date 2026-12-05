import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R1.H2.R2.H2
-- Credit: @Whamp

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R1

/-- The 2-primary restriction kernel over the 2-division field is finite. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let r := ContinuousCohomology.map φ (CategoryTheory.CategoryStruct.id
      (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1
    {x : E.tateShafarevich | (∃ k : ℕ, 2^k • x = 0) ∧ r.hom x.val = 0}.Finite

/-- Away from analytic orders zero and one, only finitely many rational 2-primary
classes occur after restriction to the field where the 2-torsion splits. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 ≠ 0 → meromorphicOrderAt L 1 ≠ 1 →
    let K := E.twoTorsionPolynomial.toPoly.SplittingField
    let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
    let r := ContinuousCohomology.map φ (CategoryTheory.CategoryStruct.id
      (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1
    ((fun x : E.tateShafarevich => r.hom x.val) ''
      {x : E.tateShafarevich | ∃ k : ℕ, 2^k • x = 0}).Finite

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2.H2 := by
  intro hker him E hE L hL h0 h1
  let K := E.twoTorsionPolynomial.toPoly.SplittingField
  let φ := Field.absoluteGaloisGroup.map (algebraMap ℚ K)
  let r := ContinuousCohomology.map φ (CategoryTheory.CategoryStruct.id
    (TopRep.res φ.toMonoidHom E.galoisRepresentation)) 1
  let f := r.hom.toAddMonoidHom.comp E.tateShafarevich.subtype
  let T := {x : E.tateShafarevich | ∃ k : ℕ, 2^k • x = 0}
  have hk : {x ∈ T | f x = 0}.Finite := hker E
  have hi : (f '' T).Finite := him E L hL h0 h1
  have fiber (y) (hy : y ∈ f '' T) : {x ∈ T | f x = y}.Finite := by
    obtain ⟨b, ⟨l, hb⟩, rfl⟩ := hy
    apply (hk.image (b + ·)).subset
    rintro x ⟨⟨k, hx⟩, he⟩
    refine ⟨x-b, ⟨⟨k+l, ?_⟩, ?_⟩, by abel⟩
    · rw [nsmul_sub, pow_add, mul_smul, mul_smul, smul_comm, hx, smul_zero, hb, smul_zero, sub_self]
    · rw [map_sub, he, sub_self]
  apply Set.finite_coe_iff.mpr
  exact (hi.biUnion fiber).subset fun x hx => Set.mem_iUnion₂.mpr ⟨_, ⟨x, hx, rfl⟩, hx, rfl⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H2_R2_H2_R1
