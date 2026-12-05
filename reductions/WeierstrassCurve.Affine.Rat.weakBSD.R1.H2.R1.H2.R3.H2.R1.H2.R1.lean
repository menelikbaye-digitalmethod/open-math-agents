import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1
import Mathlib.GroupTheory.Index

/-! Separate the square first layer of reduced Sha from the parity of its divisible part. -/

-- uses note #632050

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R1.H2.R3.H2.R1.H2
-- Credit: @theopavlove

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H2_R1

universe u

/-- The reduced quotient has square first layer, and the removed subgroup admits division by two. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
  let A := E.tateShafarevich
  let D : AddSubgroup A := ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).range
  Function.Surjective (fun x : D ↦ (2 : ℕ) • x) ∧
    ∃ r : ℕ, 0 < r ∧ Nat.card {x : A ⧸ D // (2 : ℕ) • x = 0} = r ^ 2

/-- The dyadically divisible first layer has even dimension over the field of two elements. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    (∀ p : ℕ, p.Prime → p % 8 = 3 → ∀ v : WeierstrassCurve.VariableChange ℚ,
      E ≠ v • (⟨0, 0, 0, -(p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ) ∧
      E ≠ v • (⟨0, 0, 0, 4 * (p : ℚ), 0⟩ : WeierstrassCurve.Affine ℚ)) →
    ∃ t : ℕ, Nat.card {x : E.tateShafarevich // (2 : ℕ) • x = 0 ∧
      ∀ n : ℕ, ∃ y : E.tateShafarevich, (2 ^ n : ℕ) • y = x} = 4 ^ t

lemma layer_card_quotient {A : Type u} [AddCommGroup A] (D : AddSubgroup A)
    (hD : Function.Surjective (fun x : D ↦ (2 : ℕ) • x)) :
    Nat.card (nsmulAddMonoidHom (α := A) 2).ker =
      Nat.card (nsmulAddMonoidHom (α := D) 2).ker *
        Nat.card (nsmulAddMonoidHom (α := A ⧸ D) 2).ker := by
  let T (M : Type u) [AddCommGroup M] := (nsmulAddMonoidHom (α := M) 2).ker
  let q := QuotientAddGroup.mk' D
  let f : T A →+ T (A ⧸ D) := (q.comp (T A).subtype).codRestrict _ fun a ↦ by
    change (2 : ℕ) • q a.val = 0
    rw [← map_nsmul, show (2 : ℕ) • a.val = 0 from a.property, map_zero]
  have hq (a : A) : q a = 0 ↔ a ∈ D := QuotientAddGroup.eq_zero_iff a
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨a, ha⟩ := QuotientAddGroup.mk'_surjective D z.val
    have ha' : (2 : ℕ) • a ∈ D := by
      apply (hq _).mp
      rw [map_nsmul, ha]
      exact z.property
    obtain ⟨b, hb⟩ := hD ⟨_, ha'⟩
    have hb' : (2 : ℕ) • b.val = (2 : ℕ) • a := congrArg Subtype.val hb
    refine ⟨⟨a - b.val, by change (2 : ℕ) • (a - b.val) = 0; rw [nsmul_sub, hb', sub_self]⟩,
      Subtype.ext ?_⟩
    change q (a - b.val) = z.val
    rw [map_sub, ha, (hq _).mpr b.property, sub_zero]
  let e : f.ker ≃ T D :=
    { toFun := fun a ↦ ⟨⟨a.val.val, (hq _).mp (congrArg Subtype.val a.property)⟩,
        Subtype.ext a.val.property⟩
      invFun := fun a ↦ ⟨⟨a.val.val, congrArg Subtype.val a.property⟩,
        Subtype.ext ((hq _).mpr a.val.property)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  change Nat.card (T A) = Nat.card (T D) * Nat.card (T (A ⧸ D))
  rw [← f.ker.card_mul_index, AddSubgroup.index_ker, f.range_eq_top_of_surjective hs,
    AddSubgroup.card_top, Nat.card_congr e]

lemma layer_of_intersection {A : Type*} [AddCommGroup A] :
    let D : AddSubgroup A := ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).range
    Nat.card (nsmulAddMonoidHom (α := D) 2).ker =
      Nat.card {x : A // (2 : ℕ) • x = 0 ∧ ∀ n : ℕ, ∃ y : A, (2 ^ n : ℕ) • y = x} := by
  intro D
  have hD (x : A) : x ∈ D ↔ ∀ n : ℕ, ∃ y : A, (2 ^ n : ℕ) • y = x :=
    AddSubgroup.mem_iInf
  apply Nat.card_congr
  refine ⟨fun x ↦ ⟨x.val.val, congrArg Subtype.val x.property, (hD _).mp x.val.property⟩,
    fun x ↦ ⟨⟨x.val, (hD _).mpr x.property.2⟩, Subtype.ext x.property.1⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1.H2 := by
  intro h₁ h₂ E _ hE
  let A := E.tateShafarevich
  let D : AddSubgroup A := ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).range
  obtain ⟨hD, r, hr, hqr⟩ := h₁ E
  obtain ⟨t, ht⟩ := h₂ E hE
  refine ⟨2 ^ t * r, Nat.mul_pos (Nat.two_pow_pos _) hr, ?_⟩
  change Nat.card (nsmulAddMonoidHom (α := A) 2).ker = (2 ^ t * r) ^ 2
  rw [layer_card_quotient D hD, layer_of_intersection, ht]
  change 4 ^ t * Nat.card {x : A ⧸ D // (2 : ℕ) • x = 0} = _
  rw [hqr, mul_pow, ← pow_mul, Nat.mul_comm t 2, pow_mul]
  rfl

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R3_H2_R1_H2_R1
