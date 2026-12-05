import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R3.H2.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1

private theorem card_torsion_exact {A : Type*} [AddCommGroup A] (D : AddSubgroup A) (n : ℕ)
    (hD : Function.Surjective (fun x : D => n • x)) :
    Nat.card {x : A // n • x = 0} =
      Nat.card {x : A ⧸ D // n • x = 0} * Nat.card {x : D // n • x = 0} := by
  let U := (nsmulAddMonoidHom (α := A) n).ker
  let V := (nsmulAddMonoidHom (α := A ⧸ D) n).ker
  let π := QuotientAddGroup.mk' D
  have mem (x : A) : π x = 0 ↔ x ∈ D := by
    change x ∈ π.ker ↔ x ∈ D
    rw [QuotientAddGroup.ker_mk']
  let f : U →+ V := (π.comp U.subtype).codRestrict V fun x => by
    change n • π x.val = 0
    rw [← map_nsmul, show n • x.val = 0 from x.property, map_zero]
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective D y.val
    have hxD : n • x ∈ D := (mem _).1 (by
      rw [map_nsmul, show π x = y.val from hx]
      exact y.property)
    obtain ⟨d, hd⟩ := hD ⟨n • x, hxD⟩
    have hd' : n • d.val = n • x := congrArg (fun u : D => u.val) hd
    have hzero : n • (x - d.val) = 0 := by rw [nsmul_sub, hd', sub_self]
    refine ⟨⟨x - d.val, hzero⟩, Subtype.ext ?_⟩
    change π (x - d.val) = y.val
    rw [map_sub, (mem _).2 d.property, sub_zero]
    exact hx
  let e : f.ker ≃ {x : D // n • x = 0} :=
    { toFun := fun x =>
        ⟨⟨x.val.val, (mem _).1 (congrArg (fun u : V => u.val) x.property)⟩,
          Subtype.ext x.val.property⟩
      invFun := fun x =>
        ⟨⟨x.val.val, congrArg (fun u : D => u.val) x.property⟩,
          Subtype.ext ((mem _).2 x.val.property)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change Nat.card U = Nat.card V * Nat.card {x : D // n • x = 0}
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hf).toEquiv, Nat.card_congr e]

/-- The 3-torsion in the nondivisible quotient has square order, as in the
odd-prime case of the Cassels--Tate pairing theorem. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic],
    ∃ D : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) ∧
      (∀ B : AddSubgroup E.tateShafarevich,
        (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) ∧
      IsSquare (Nat.card {x : E.tateShafarevich ⧸ D // (3 : ℕ) • x = 0})

/-- The divisible part contributes square 3-torsion. This asks only for its
3-primary corank parity, rather than for vanishing of the whole divisible part. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (D : AddSubgroup E.tateShafarevich),
    (∀ n : ℕ, 0 < n → Function.Surjective (fun x : D => n • x)) →
    (∀ B : AddSubgroup E.tateShafarevich,
      (∀ n : ℕ, 0 < n → Function.Surjective (fun x : B => n • x)) → B ≤ D) →
    IsSquare (Nat.card {x : D // (3 : ℕ) • x = 0})

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1.H2 := by
  intro hq hd K _ _ _ E _
  obtain ⟨D, hdiv, hmax, hsq⟩ := hq K E
  rw [card_torsion_exact D 3 (hdiv 3 (by decide))]
  exact hsq.mul (hd K E D hdiv hmax)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R3_H2_R1_H2_R1
