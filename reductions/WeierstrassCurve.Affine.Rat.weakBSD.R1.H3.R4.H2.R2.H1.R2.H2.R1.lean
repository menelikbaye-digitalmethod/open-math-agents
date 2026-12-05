import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H2_R1

def H1 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    Module.Finite ℤ W.Point

def H2 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → d ≤ 1 → Module.finrank ℤ W.Point = d

def H3 : Prop :=
  ∀ A B : ℤ, 4*A^3+27*B^2 ≠ 0 →
    (∀ m : ℕ, 2 ≤ m → ¬ ((m:ℤ)^4 ∣ A ∧ (m:ℤ)^6 ∣ B)) →
    (∀ r : ℤ, r^3+A*r+B ≠ 0) →
    let W : WeierstrassCurve.Affine ℚ := ⟨0,0,0,(A:ℚ),(B:ℚ)⟩
    ∀ (L : ℂ → ℂ) (d : ℕ), HasseWeil.HasMeromorphicContinuation W L →
      meromorphicOrderAt L 1 = d → d ≤ 1 → Finite W.tateShafarevich

-- Adapted from card_mod_of_coprime_torsion in the merged number-field R3.H3.R2 reduction.
theorem quotient_rank (A : Type*) [AddCommGroup A] [Module.Finite ℤ A]
    (h : Function.Injective (nsmulAddMonoidHom (α := A) 2)) :
    Nat.card (A ⧸ (nsmulAddMonoidHom (α := A) 2).range) = 2 ^ Module.finrank ℤ A := by
  let T := Submodule.torsion ℤ A
  let : Finite T := Module.finite_of_fg_torsion _ Submodule.torsion_isTorsion
  let f : T → T := fun x => 2 • x
  have hi : Function.Injective f := by
    intro x y eq
    apply Subtype.ext
    exact h (congrArg Subtype.val eq)
  have hs : Function.Surjective f := Finite.surjective_of_injective hi
  let q := T.mkQ.toAddMonoidHom
  let H := (nsmulAddMonoidHom (α := A) 2).range
  have hker : q.ker ≤ H := by
    intro x hx
    have hxT : x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp hx
    obtain ⟨y, hy⟩ := hs ⟨x, hxT⟩
    exact ⟨y.val, congrArg Subtype.val hy⟩
  have hmap : H.map q = (nsmulAddMonoidHom (α := A ⧸ T) 2).range := by
    ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨q y, (map_nsmul q 2 y).symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨z, rfl⟩ := T.mkQ_surjective y
      exact ⟨2 • z, ⟨z, rfl⟩, map_nsmul q 2 z⟩
  change H.index = _
  rw [← H.index_map_eq (f := q) T.mkQ_surjective hker, hmap,
    AddSubgroup.index_range_nsmul, finrank_quotient_eq_of_le_torsion (le_refl T)]

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.H2 := by
  intro hfg hrank hsha A B hdisc hprim hroot W L d hL hord hd
  let : Module.Finite ℤ W.Point := hfg A B hdisc
  let : Finite W.tateShafarevich := hsha A B hdisc hprim hroot L d hL hord hd
  constructor
  · rw [quotient_rank W.Point
      (OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2.short_double_injective A B hroot)]
    rw [hrank A B hdisc hprim hroot L d hL hord hd]
  · refine ⟨Nat.card W.tateShafarevich, fun n => ⟨?_, ?_⟩⟩
    · apply Nat.card_ne_zero.mpr
      exact ⟨⟨⟨0, by simp⟩⟩, inferInstance⟩
    · exact Nat.card_le_card_of_injective Subtype.val Subtype.val_injective

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R4_H2_R2_H1_R2_H2_R1
