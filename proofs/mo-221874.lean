/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import OMAStatements.S_mo_221874

namespace OMA.P_mo_221874

open OMA.S_mo_221874
open scoped commutatorElement IsMulCommutative

section GroupHelpers

private lemma isMulCommutative_center (G : Type*) [Group G] :
    IsMulCommutative (Subgroup.center G) :=
  ⟨⟨fun a b => Subtype.ext (Subgroup.mem_center_iff.mp b.2 a)⟩⟩

private lemma isMulCommutative_quotCenter {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) :
    IsMulCommutative (G ⧸ Subgroup.center G) :=
  ⟨⟨fun qa qb => by
    induction qa using QuotientGroup.induction_on with | H x =>
    induction qb using QuotientGroup.induction_on with | H y =>
    change QuotientGroup.mk (x * y) = QuotientGroup.mk (y * x)
    rw [QuotientGroup.eq]
    have hcomm : (x * y)⁻¹ * (y * x) = ⁅y⁻¹, x⁻¹⁆ := by
      rw [commutatorElement_def]
      group
    rw [hcomm]
    exact (class2Comm hclass y⁻¹ x⁻¹).2⟩⟩

private lemma isAddCommutative_additive {M : Type*} [Mul M] [IsMulCommutative M] :
    IsAddCommutative (Additive M) :=
  ⟨⟨fun a b => congrArg Additive.ofMul (mul_comm' a.toMul b.toMul)⟩⟩

private lemma class2Comm_mul_left {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (a b c : G) :
    class2Comm hclass (a * b) c = class2Comm hclass a c * class2Comm hclass b c := by
  ext
  change ⁅a * b, c⁆ = ⁅a, c⁆ * ⁅b, c⁆
  rw [commutatorElement_def, commutatorElement_def, commutatorElement_def]
  have hbc : b * c * b⁻¹ * c⁻¹ * a = a * (b * c * b⁻¹ * c⁻¹) := by
    have h := (Subgroup.mem_center_iff.mp (class2Comm hclass b c).2 a).symm
    simpa only [class2Comm, commutatorElement_def] using h
  have hcom : (b * c * b⁻¹ * c⁻¹) * (a * c * a⁻¹ * c⁻¹) =
      (a * c * a⁻¹ * c⁻¹) * (b * c * b⁻¹ * c⁻¹) := by
    have h := Subgroup.mem_center_iff.mp (class2Comm hclass a c).2 (b * c * b⁻¹ * c⁻¹)
    simpa only [class2Comm, commutatorElement_def] using h
  calc a * b * c * (a * b)⁻¹ * c⁻¹
      = a * (b * c * b⁻¹ * c⁻¹) * c * a⁻¹ * c⁻¹ := by group
    _ = (b * c * b⁻¹ * c⁻¹) * (a * c * a⁻¹ * c⁻¹) := by
        rw [← hbc]
        group
    _ = (a * c * a⁻¹ * c⁻¹) * (b * c * b⁻¹ * c⁻¹) := hcom

private lemma class2Comm_pow_left {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (x y : G) (n : ℕ) :
    class2Comm hclass (x ^ n) y = (class2Comm hclass x y) ^ n := by
  induction n with
  | zero =>
    ext
    simp [class2Comm]
  | succ n ih =>
    rw [pow_succ, pow_succ, class2Comm_mul_left hclass (x ^ n) x y, ih]

private lemma class2Comm_eq_quot {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (x y : G) :
    class2Comm hclass x y = class2QuotComm hclass (QuotientGroup.mk x) (QuotientGroup.mk y) :=
  rfl

private lemma class2Comm_eq_of_mk_eq {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) {x₁ x₂ : G} (y : G)
    (hx : (QuotientGroup.mk x₁ : G ⧸ Subgroup.center G) = QuotientGroup.mk x₂) :
    class2Comm hclass y x₁ = class2Comm hclass y x₂ := by
  rw [class2Comm_eq_quot, class2Comm_eq_quot, hx]

private lemma isMulTorsionFree_quotCenter {G : Type*} [Group G] [IsMulTorsionFree G]
    [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G ≤ 2) :
    IsMulTorsionFree (G ⧸ Subgroup.center G) where
  pow_left_injective {n} hn := by
    let := isMulCommutative_quotCenter hclass
    refine (injective_iff_map_eq_one
      (powMonoidHom n : (G ⧸ Subgroup.center G) →* G ⧸ Subgroup.center G)).mpr ?_
    intro qa hqa
    induction qa using QuotientGroup.induction_on with | H x =>
    change (QuotientGroup.mk x : G ⧸ Subgroup.center G) ^ n = 1 at hqa
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hqa
    rw [QuotientGroup.eq_one_iff, Subgroup.mem_center_iff]
    intro y
    have hcomm1 : class2Comm hclass (x ^ n) y = 1 := by
      ext
      change ⁅x ^ n, y⁆ = 1
      rw [commutatorElement_eq_one_iff_mul_comm]
      exact (Subgroup.mem_center_iff.mp hqa y).symm
    rw [class2Comm_pow_left] at hcomm1
    have hpow1 : ⁅x, y⁆ ^ n = 1 := by
      have h := congrArg Subtype.val hcomm1
      simpa [class2Comm] using h
    have hx1 : ⁅x, y⁆ = 1 := (pow_eq_one_iff_left hn).mp hpow1
    rw [commutatorElement_eq_one_iff_mul_comm] at hx1
    exact hx1.symm

private lemma projective_additive_subgroup_quot {G : Type*} [Group G] [Group.FG G] [IsMulTorsionFree G]
    [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G ≤ 2)
    [IsMulCommutative (G ⧸ Subgroup.center G)]
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    (A : Subgroup (G ⧸ Subgroup.center G)) :
    Module.Projective ℤ (Additive A) := by
  let : IsMulTorsionFree (G ⧸ Subgroup.center G) := isMulTorsionFree_quotCenter hclass
  let : Group.FG (G ⧸ Subgroup.center G) := QuotientGroup.fg (Subgroup.center G)
  let : AddGroup.FG (Additive (G ⧸ Subgroup.center G)) := AddGroup.fg_of_group_fg
  let : Module.Finite ℤ (Additive (G ⧸ Subgroup.center G)) :=
    Module.Finite.iff_addGroup_fg.mpr inferInstance
  let AS : Submodule ℤ (Additive (G ⧸ Subgroup.center G)) := AddSubgroup.toIntSubmodule A.toAddSubgroup
  have hfg : AS.FG := IsNoetherian.noetherian AS
  let : Module.Finite ℤ AS := Module.Finite.iff_fg.mpr hfg
  let : IsAddTorsionFree AS :=
    { nsmul_right_injective := fun {_} hn _ _ hab =>
        Subtype.ext (nsmul_right_injective hn (congrArg Subtype.val hab)) }
  let : Module.Projective ℤ AS := Module.Projective.of_free
  let eAdd : AS ≃+ Additive A :=
    { toFun := fun x => Additive.ofMul ⟨x.1.toMul, x.2⟩
      invFun := fun x => ⟨Additive.ofMul x.toMul.1, x.toMul.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let e : AS ≃ₗ[ℤ] Additive A :=
    { eAdd with
      map_smul' := fun c x => by
        dsimp only [RingHom.id_apply]
        exact map_zsmul eAdd c x }
  exact Module.Projective.of_equiv' e

end GroupHelpers

section IndexFormulas

private lemma normal_index_eq_comap_mul_map {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    (N.comap (Subgroup.center G).subtype).index *
      (N.map (QuotientGroup.mk' (Subgroup.center G))).index = N.index := by
  let π := QuotientGroup.mk' (Subgroup.center G)
  have hmap : (N.map π).index = (Subgroup.center G ⊔ N).index := by
    rw [← Subgroup.index_comap_of_surjective (N.map π)
        (QuotientGroup.mk'_surjective (Subgroup.center G)),
      Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_comm]
  have hcomap : (N.comap (Subgroup.center G).subtype).index = N.relIndex (Subgroup.center G) := by
    rw [Subgroup.index_comap, Subgroup.range_subtype]
  rw [hmap, hcomap, ← Subgroup.relIndex_sup_right (H := Subgroup.center G) (K := N)]
  exact Subgroup.relIndex_mul_index le_sup_right

private def quotProj {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) :
    AssocLieRing G hclass →+ Additive (G ⧸ Subgroup.center G) where
  toFun u := u.quot
  map_zero' := rfl
  map_add' _ _ := rfl

private def centIncl {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) :
    Additive (Subgroup.center G) →+ AssocLieRing G hclass where
  toFun z := ⟨0, z⟩
  map_zero' := rfl
  map_add' _ _ := congrArg₂ AssocLieRing.mk (zero_add 0).symm rfl

private lemma centIncl_apply {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (z : Additive (Subgroup.center G)) :
    centIncl hclass z = ⟨0, z⟩ := rfl

private lemma quotProj_surjective {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : Function.Surjective (quotProj hclass) :=
  fun q => ⟨⟨q, 0⟩, rfl⟩

private lemma centIncl_injective {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) : Function.Injective (centIncl hclass) := by
  intro a b h
  rw [centIncl_apply, centIncl_apply] at h
  exact congrArg AssocLieRing.cent h

private lemma centIncl_range_eq_quotProj_ker {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) :
    (centIncl hclass).range = (quotProj hclass).ker := by
  ext u
  constructor
  · rintro ⟨z, rfl⟩
    rw [centIncl_apply]
    rfl
  · intro hu
    refine ⟨u.cent, ?_⟩
    rw [centIncl_apply]
    cases u with | mk uq uc =>
    change AssocLieRing.mk 0 uc = AssocLieRing.mk uq uc
    congr 1
    exact hu.symm

private lemma toAddSubgroup_symm_index {G : Type*} [Group G] (H : AddSubgroup (Additive G)) :
    (Subgroup.toAddSubgroup.symm H).index = H.index := by
  have h : (Subgroup.toAddSubgroup.symm H).toAddSubgroup = H :=
    Subgroup.toAddSubgroup.apply_symm_apply H
  rw [← Subgroup.index_toAddSubgroup, h]

private lemma lieIdeal_index_eq_comap_mul_map {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (I : LieIdeal ℤ (AssocLieRing G hclass)) :
    (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)).index *
      (I.toSubmodule.toAddSubgroup.map (quotProj hclass)).index =
      I.toSubmodule.toAddSubgroup.index := by
  let Iadd := I.toSubmodule.toAddSubgroup
  let : AddSubgroup.Normal Iadd := AddSubgroup.normal_of_isAddCommutative Iadd
  have hmap : (Iadd.map (quotProj hclass)).index =
      ((centIncl hclass).range ⊔ Iadd).index := by
    rw [← AddSubgroup.index_comap_of_surjective (Iadd.map (quotProj hclass))
        (quotProj_surjective hclass),
      AddSubgroup.comap_map_eq, ← centIncl_range_eq_quotProj_ker hclass, sup_comm]
  have hcomap : (Iadd.comap (centIncl hclass)).index =
      Iadd.relIndex (centIncl hclass).range := by
    rw [AddSubgroup.index_comap]
  rw [hmap, hcomap, ← AddSubgroup.relIndex_sup_right (H := (centIncl hclass).range) (K := Iadd)]
  exact AddSubgroup.relIndex_mul_index le_sup_right

end IndexFormulas

section AdmissiblePairs

private structure AdmissiblePair (G : Type*) [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) where
  A : Subgroup (G ⧸ Subgroup.center G)
  K : Subgroup (Subgroup.center G)
  hadm : ∀ g x : G, QuotientGroup.mk' (Subgroup.center G) x ∈ A → class2Comm hclass g x ∈ K

private lemma admissiblePair_ext {G : Type*} [Group G] [Group.IsNilpotent G]
    {hclass : Group.nilpotencyClass G ≤ 2} {P₁ P₂ : AdmissiblePair G hclass}
    (hA : P₁.A = P₂.A) (hK : P₁.K = P₂.K) : P₁ = P₂ := by
  cases P₁; cases P₂
  simp only [AdmissiblePair.mk.injEq]
  exact ⟨hA, hK⟩

private def normalAdmissible {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (N : Subgroup G) [N.Normal] :
    AdmissiblePair G hclass where
  A := N.map (QuotientGroup.mk' (Subgroup.center G))
  K := N.comap (Subgroup.center G).subtype
  hadm := by
    intro g x hx
    rw [Subgroup.mem_map] at hx
    obtain ⟨n, hn, hnx⟩ := hx
    rw [Subgroup.mem_comap, Subgroup.coe_subtype]
    have hcomm_eq : class2Comm hclass g x = class2Comm hclass g n :=
      class2Comm_eq_of_mk_eq hclass g hnx.symm
    have hval : (class2Comm hclass g x).1 = ⁅g, n⁆ := by
      have := congrArg Subtype.val hcomm_eq
      simpa only [class2Comm] using this
    rw [hval, commutatorElement_def]
    exact N.mul_mem (Subgroup.Normal.conj_mem inferInstance n hn g) (N.inv_mem hn)

private def lieIdealAdmissible {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (I : LieIdeal ℤ (AssocLieRing G hclass)) :
    AdmissiblePair G hclass where
  A := Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass))
  K := Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass))
  hadm := by
    intro g x hx
    change Additive.ofMul (QuotientGroup.mk x) ∈ I.toSubmodule.toAddSubgroup.map (quotProj hclass) at hx
    rw [AddSubgroup.mem_map] at hx
    obtain ⟨u, huI, huq⟩ := hx
    have hu_mem : u ∈ I := huI
    let v : AssocLieRing G hclass := ⟨Additive.ofMul (QuotientGroup.mk g), 0⟩
    have hbr : ⁅v, u⁆ ∈ I := I.lie_mem hu_mem
    have hbr_eq : ⁅v, u⁆ = centIncl hclass (Additive.ofMul (class2Comm hclass g x)) := by
      rw [centIncl_apply]
      change AssocLieRing.mk 0 (Additive.ofMul (class2QuotComm hclass v.quot.toMul u.quot.toMul)) =
        AssocLieRing.mk 0 (Additive.ofMul (class2Comm hclass g x))
      congr 2
      have h1 : v.quot.toMul = QuotientGroup.mk g := rfl
      have h2 : u.quot.toMul = QuotientGroup.mk x := by
        change (quotProj hclass u).toMul = QuotientGroup.mk x
        rw [huq]
        rfl
      rw [h1, h2]
      rfl
    change Additive.ofMul (class2Comm hclass g x) ∈ I.toSubmodule.toAddSubgroup.comap (centIncl hclass)
    rw [AddSubgroup.mem_comap, ← hbr_eq]
    exact hbr

end AdmissiblePairs

section SectionBijection

private noncomputable def sectionEquivHom {E A M : Type*}
    [AddCommGroup E] [AddCommGroup A] [AddCommGroup M] [Module.Projective ℤ A]
    (p : E →+ A) (hp : Function.Surjective p)
    (j : M →+ E) (hj : Function.Injective j) (hj_range : j.range = p.ker) :
    { s : A →+ E // p.comp s = AddMonoidHom.id A } ≃ (A →+ M) := by
  classical
  have hp_lin : Function.Surjective p.toIntLinearMap := hp
  have hex := Module.projective_lifting_property p.toIntLinearMap LinearMap.id hp_lin
  let s₀_lin : A →ₗ[ℤ] E := Classical.choose hex
  have hs₀_lin : p.toIntLinearMap.comp s₀_lin = LinearMap.id := Classical.choose_spec hex
  let s₀ : A →+ E := s₀_lin.toAddMonoidHom
  have hs₀ : p.comp s₀ = AddMonoidHom.id A := by
    ext a
    exact LinearMap.congr_fun hs₀_lin a
  have hdiff : ∀ (s : A →+ E), p.comp s = AddMonoidHom.id A → ∀ a : A, ∃ m : M, j m = s a - s₀ a := by
    intro s hs a
    have hker : s a - s₀ a ∈ p.ker := by
      rw [AddMonoidHom.mem_ker, map_sub]
      have h1 : p (s a) = a := DFunLike.congr_fun hs a
      have h2 : p (s₀ a) = a := DFunLike.congr_fun hs₀ a
      rw [h1, h2, sub_self]
    rw [← hj_range, AddMonoidHom.mem_range] at hker
    exact hker
  have h_inv : ∀ ψ : A →+ M, p.comp (s₀ + j.comp ψ) = AddMonoidHom.id A := fun ψ =>
    AddMonoidHom.ext fun a => by
      change p (s₀ a + j (ψ a)) = a
      have h1 : p (s₀ a) = a := DFunLike.congr_fun hs₀ a
      have hker : p (j (ψ a)) = 0 := by
        rw [← AddMonoidHom.mem_ker, ← hj_range]
        exact ⟨ψ a, rfl⟩
      rw [map_add, h1, hker, add_zero]
  refine
    { toFun := fun s =>
        { toFun := fun a => Classical.choose (hdiff s.1 s.2 a)
          map_zero' := by
            apply hj
            rw [Classical.choose_spec (hdiff s.1 s.2 0), map_zero, map_zero, map_zero, sub_self]
          map_add' := fun a b => by
            apply hj
            have h1 : j (Classical.choose (hdiff s.1 s.2 (a + b))) = s.1 (a + b) - s₀ (a + b) :=
              Classical.choose_spec (hdiff s.1 s.2 (a + b))
            have h2 : j (Classical.choose (hdiff s.1 s.2 a)) = s.1 a - s₀ a :=
              Classical.choose_spec (hdiff s.1 s.2 a)
            have h3 : j (Classical.choose (hdiff s.1 s.2 b)) = s.1 b - s₀ b :=
              Classical.choose_spec (hdiff s.1 s.2 b)
            rw [map_add j, h1, h2, h3, map_add, map_add]
            abel }
      invFun := fun φ => ⟨s₀ + j.comp φ, h_inv φ⟩
      left_inv := fun s => by
        ext a
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.coe_mk,
          ZeroHom.coe_mk]
        rw [Classical.choose_spec (hdiff s.1 s.2 a)]
        abel
      right_inv := fun φ => by
        ext a
        apply hj
        simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        rw [Classical.choose_spec (hdiff (s₀ + j.comp φ) (h_inv φ) a)]
        simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, add_sub_cancel_left] }

end SectionBijection

section FiberEquivalences

private noncomputable def groupFiberEquivHom {G : Type*} [Group G] [Group.FG G] [IsMulTorsionFree G]
    [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    [IsMulCommutative (G ⧸ Subgroup.center G)] [IsMulCommutative (Subgroup.center G)]
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))] :
    { N : Subgroup G // N.Normal ∧ N.map (QuotientGroup.mk' (Subgroup.center G)) = P.A ∧
        N.comap (Subgroup.center G).subtype = P.K } ≃
      (P.A.toAddSubgroup →+ (Additive (Subgroup.center G) ⧸ P.K.toAddSubgroup)) := by
  classical
  let π := QuotientGroup.mk' (Subgroup.center G)
  let ι := (Subgroup.center G).subtype
  let H : Subgroup G := P.A.comap π
  let KG : Subgroup G := P.K.map ι
  let KH : Subgroup H := KG.subgroupOf H
  have hKH_norm : KH.Normal := by
    refine ⟨fun ⟨k, hkH⟩ hk ⟨h, hhH⟩ => ?_⟩
    change h * k * h⁻¹ ∈ KG
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hk
    obtain ⟨z, hzK, rfl⟩ := hk
    have hcomm : h * z.1 * h⁻¹ = z.1 := by
      have hzc := Subgroup.mem_center_iff.mp z.2 h
      rw [hzc]
      group
    change h * z.1 * h⁻¹ ∈ KG
    rw [hcomm]
    exact Subgroup.mem_map_of_mem _ hzK
  letI : KH.Normal := hKH_norm
  let πG : H ⧸ KH →* P.A :=
    QuotientGroup.lift KH
      { toFun := fun h => ⟨π h.1, h.2⟩
        map_one' := Subtype.ext (map_one π)
        map_mul' := fun h₁ h₂ => Subtype.ext (map_mul π h₁.1 h₂.1) }
      (by
        intro ⟨k, hkH⟩ hk
        change (⟨π k, hkH⟩ : P.A) = 1
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hk
        obtain ⟨z, _, hzk⟩ := hk
        ext
        change π k = 1
        have hzk' : z.1 = k := hzk
        rw [← hzk']
        exact (QuotientGroup.eq_one_iff _).mpr z.2)
  have hπG_surj : Function.Surjective πG := by
    rintro ⟨q, hq⟩
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) q
    exact ⟨QuotientGroup.mk ⟨g, hq⟩, rfl⟩
  let jG : (Subgroup.center G ⧸ P.K) →* (H ⧸ KH) :=
    QuotientGroup.lift P.K
      { toFun := fun z => QuotientGroup.mk ⟨z.1, by
          change π z.1 ∈ P.A
          have h1 : π z.1 = 1 := (QuotientGroup.eq_one_iff _).mpr z.2
          rw [h1]
          exact P.A.one_mem⟩
        map_one' := rfl
        map_mul' := fun z₁ z₂ => rfl }
      (by
        intro z hz
        change (QuotientGroup.mk (⟨z.1, _⟩ : H) : H ⧸ KH) = 1
        rw [QuotientGroup.eq_one_iff]
        exact Subgroup.mem_map_of_mem _ hz)
  have hjG_inj : Function.Injective jG := by
    rw [injective_iff_map_eq_one]
    intro qz hqz
    induction qz using QuotientGroup.induction_on with | H z =>
    change (QuotientGroup.mk (⟨z.1, _⟩ : H) : H ⧸ KH) = 1 at hqz
    rw [QuotientGroup.eq_one_iff] at hqz
    rw [QuotientGroup.eq_one_iff]
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hqz
    obtain ⟨z', hz', hz'eq⟩ := hqz
    have : z' = z := Subtype.ext hz'eq
    rwa [← this]
  have hjG_range : jG.range = πG.ker := by
    ext q
    constructor
    · rintro ⟨qz, rfl⟩
      induction qz using QuotientGroup.induction_on with | H z =>
      have hmem_z : z.1 ∈ H := by
        change π z.1 ∈ P.A
        dsimp only [π]
        rw [QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff _).mpr z.2]
        exact P.A.one_mem
      have h1 : πG (jG (QuotientGroup.mk z)) = ⟨π z.1, hmem_z⟩ := rfl
      rw [MonoidHom.mem_ker, h1]
      exact Subtype.ext ((QuotientGroup.eq_one_iff _).mpr z.2)
    · intro hq
      induction q using QuotientGroup.induction_on with | H h =>
      rw [MonoidHom.mem_ker] at hq
      have hz : h.1 ∈ Subgroup.center G := by
        rw [← QuotientGroup.ker_mk' (Subgroup.center G), MonoidHom.mem_ker]
        exact congrArg Subtype.val hq
      refine ⟨QuotientGroup.mk ⟨h.1, hz⟩, rfl⟩
  have hquot_comm : IsMulCommutative (H ⧸ KH) :=
    ⟨⟨fun q₁ q₂ => by
      induction q₁ using QuotientGroup.induction_on with | H h₁ =>
      induction q₂ using QuotientGroup.induction_on with | H h₂ =>
      change QuotientGroup.mk (h₁ * h₂) = QuotientGroup.mk (h₂ * h₁)
      rw [QuotientGroup.eq]
      change (h₁.1 * h₂.1)⁻¹ * (h₂.1 * h₁.1) ∈ KG
      have hcomm : (h₁.1 * h₂.1)⁻¹ * (h₂.1 * h₁.1) = ⁅h₂.1⁻¹, h₁.1⁻¹⁆ := by
        rw [commutatorElement_def]
        group
      rw [hcomm]
      have hh₁ : π h₁.1⁻¹ ∈ P.A := P.A.inv_mem h₁.2
      exact ⟨class2Comm hclass h₂.1⁻¹ h₁.1⁻¹, P.hadm h₂.1⁻¹ h₁.1⁻¹ hh₁, rfl⟩⟩⟩
  let := hquot_comm
  let : IsAddCommutative (Additive (H ⧸ KH)) := isAddCommutative_additive
  let : IsAddCommutative (Additive P.A) := isAddCommutative_additive
  let : IsAddCommutative (Additive (Subgroup.center G ⧸ P.K)) := isAddCommutative_additive
  -- Step A: Fiber of N bijects with multiplicative sections of πG
  have hNbar_bij : ∀ (N : Subgroup G), N.map π = P.A → N.comap ι = P.K →
      Function.Bijective (πG.comp ((N.subgroupOf H).map (QuotientGroup.mk' KH)).subtype) := by
    intro N hN_map hN_comap
    have hNH : N ≤ H := by
      intro n hn
      change π n ∈ P.A
      rw [← hN_map]
      exact Subgroup.mem_map_of_mem _ hn
    have hKN : KG ≤ N := by
      rintro x ⟨z, hzK, rfl⟩
      rw [← hN_comap] at hzK
      exact hzK
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨q, hq⟩ hq1
      induction q using QuotientGroup.induction_on with | H h =>
      rw [Subgroup.mem_map] at hq
      obtain ⟨⟨n, hnH⟩, hnN, hnq⟩ := hq
      have hhn : h⁻¹ * n ∈ KG := by
        have hmk : (QuotientGroup.mk' KH (⟨n, hnH⟩⁻¹ * h) : H ⧸ KH) = 1 := by
          rw [map_mul, map_inv, hnq, QuotientGroup.mk'_apply, inv_mul_cancel]
        rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk
        have hinv : h.1⁻¹ * n ∈ KG := by
          have := KG.inv_mem hmk
          simpa [mul_inv_rev] using this
        exact hinv
      have hn_in_N : n ∈ N := hnN
      have hh_in_N : h.1 ∈ N := by
        have h1 : h.1 = n * (h.1⁻¹ * n)⁻¹ := by group
        rw [h1]
        exact N.mul_mem hn_in_N (N.inv_mem (hKN hhn))
      have hh_in_Z : h.1 ∈ Subgroup.center G := by
        rw [← QuotientGroup.ker_mk' (Subgroup.center G), MonoidHom.mem_ker]
        exact congrArg Subtype.val hq1
      have hh_in_K : ⟨h.1, hh_in_Z⟩ ∈ P.K := by
        rw [← hN_comap]
        exact hh_in_N
      apply Subtype.ext
      change QuotientGroup.mk h = 1
      rw [QuotientGroup.eq_one_iff]
      exact ⟨⟨h.1, hh_in_Z⟩, hh_in_K, rfl⟩
    · rintro ⟨a, ha⟩
      rw [← hN_map, Subgroup.mem_map] at ha
      obtain ⟨n, hnN, rfl⟩ := ha
      have hnH : n ∈ H := hNH hnN
      refine ⟨⟨QuotientGroup.mk ⟨n, hnH⟩, Subgroup.mem_map_of_mem _ hnN⟩, rfl⟩
  let eSec :
      { N : Subgroup G // N.Normal ∧ N.map π = P.A ∧ N.comap ι = P.K } ≃
        { s : P.A →* (H ⧸ KH) // πG.comp s = MonoidHom.id P.A } :=
    { toFun := fun ⟨N, _, hN_map, hN_comap⟩ =>
        let Nbar : Subgroup (H ⧸ KH) := (N.subgroupOf H).map (QuotientGroup.mk' KH)
        let eNbar : Nbar ≃* P.A :=
          MulEquiv.ofBijective (πG.comp Nbar.subtype) (hNbar_bij N hN_map hN_comap)
        ⟨Nbar.subtype.comp eNbar.symm.toMonoidHom, by
          ext a
          have h1 : eNbar (eNbar.symm a) = a := eNbar.apply_symm_apply a
          exact congrArg Subtype.val h1⟩
      invFun := fun ⟨s, hs⟩ =>
        let N : Subgroup G := ((s.range).comap (QuotientGroup.mk' KH)).map H.subtype
        have hN_mem : ∀ x, x ∈ N ↔ ∃ hx : x ∈ H, QuotientGroup.mk ⟨x, hx⟩ ∈ s.range := by
          intro x
          constructor
          · rintro ⟨⟨x', hx'⟩, hx's, rfl⟩
            exact ⟨hx', hx's⟩
          · rintro ⟨hx, hxs⟩
            exact ⟨⟨x, hx⟩, hxs, rfl⟩
        have hN_norm : N.Normal := by
          refine ⟨fun n hn g => ?_⟩
          rw [hN_mem] at hn ⊢
          obtain ⟨hnH, hns⟩ := hn
          have hcomm_mem : ⁅g, n⁆ ∈ KG := by
            have h := P.hadm g n hnH
            exact ⟨class2Comm hclass g n, h, rfl⟩
          have hgng_H : g * n * g⁻¹ ∈ H := by
            have h1 : g * n * g⁻¹ = ⁅g, n⁆ * n := by
              rw [commutatorElement_def]
              group
            rw [h1]
            have hcomm_H : ⁅g, n⁆ ∈ H := by
              obtain ⟨z, _, hz⟩ := hcomm_mem
              change π ⁅g, n⁆ ∈ P.A
              have hz' : z.1 = ⁅g, n⁆ := hz
              have hπz : π z.1 = 1 := by
                dsimp only [π]
                rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
                exact z.2
              rw [← hz', hπz]
              exact P.A.one_mem
            exact H.mul_mem hcomm_H hnH
          refine ⟨hgng_H, ?_⟩
          have h1 : (QuotientGroup.mk (⟨g * n * g⁻¹, hgng_H⟩ : H) : H ⧸ KH) =
              QuotientGroup.mk (⟨n, hnH⟩ : H) := by
            rw [QuotientGroup.eq]
            change (⟨g * n * g⁻¹, hgng_H⟩ : H).1⁻¹ * n ∈ KG
            have h2 : (g * n * g⁻¹)⁻¹ * n = ⁅g, n⁻¹⁆ := by
              rw [commutatorElement_def]
              group
            rw [h2]
            have hn_inv_H : π n⁻¹ ∈ P.A := P.A.inv_mem hnH
            exact ⟨class2Comm hclass g n⁻¹, P.hadm g n⁻¹ hn_inv_H, rfl⟩
          rwa [h1]
        have hN_map : N.map π = P.A := by
          ext a
          constructor
          · rintro ⟨x, hxN, rfl⟩
            exact ((hN_mem x).mp hxN).1
          · intro ha
            obtain ⟨⟨x, hxH⟩, hxs⟩ := QuotientGroup.mk'_surjective KH (s ⟨a, ha⟩)
            have hxN : x ∈ N := (hN_mem x).mpr ⟨hxH, ⟨⟨a, ha⟩, hxs.symm⟩⟩
            have hπx : π x = a := by
              have h1 : πG (QuotientGroup.mk' KH ⟨x, hxH⟩) = (πG.comp s) ⟨a, ha⟩ := congrArg πG hxs
              have h2 : πG (QuotientGroup.mk' KH ⟨x, hxH⟩) = ⟨π x, hxH⟩ := rfl
              rw [h2, DFunLike.congr_fun hs ⟨a, ha⟩] at h1
              exact congrArg Subtype.val h1
            exact ⟨x, hxN, hπx⟩
        have hN_comap : N.comap ι = P.K := by
          ext z
          rw [Subgroup.mem_comap, Subgroup.coe_subtype, hN_mem]
          constructor
          · rintro ⟨hzH, a, ha⟩
            have hπz : π z.1 = 1 := (QuotientGroup.eq_one_iff _).mpr z.2
            have ha1 : a = 1 := by
              have h1 : (πG.comp s) a = πG (QuotientGroup.mk ⟨z.1, hzH⟩) := congrArg πG ha
              have h2 : πG (QuotientGroup.mk ⟨z.1, hzH⟩) = ⟨π z.1, hzH⟩ := rfl
              rw [DFunLike.congr_fun hs a, h2] at h1
              have h1' : (a : G ⧸ Subgroup.center G) = π z.1 := congrArg Subtype.val h1
              exact Subtype.ext (h1'.trans hπz)
            subst ha1
            rw [map_one] at ha
            have hmem : (⟨z.1, hzH⟩ : H) ∈ KH := (QuotientGroup.eq_one_iff _).mp ha.symm
            rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hmem
            obtain ⟨z', hz'K, hz'eq⟩ := hmem
            have : z' = z := Subtype.ext hz'eq
            rwa [← this]
          · intro hzK
            have hzH : z.1 ∈ H := by
              change π z.1 ∈ P.A
              rw [show π z.1 = 1 from (QuotientGroup.eq_one_iff _).mpr z.2]
              exact P.A.one_mem
            refine ⟨hzH, 1, ?_⟩
            rw [map_one]
            symm
            rw [QuotientGroup.eq_one_iff]
            exact Subgroup.mem_map_of_mem _ hzK
        ⟨N, hN_norm, hN_map, hN_comap⟩
      left_inv := fun ⟨N, hN_norm, hN_map, hN_comap⟩ => Subtype.ext <| Subgroup.ext fun x => by
        dsimp only
        rw [Subgroup.mem_map]
        have hNH : N ≤ H := by
          intro n hn
          change π n ∈ P.A
          rw [← hN_map]
          exact Subgroup.mem_map_of_mem _ hn
        have hKN : KG ≤ N := by
          rintro y ⟨z, hzK, rfl⟩
          rw [← hN_comap] at hzK
          exact hzK
        constructor
        · rintro ⟨⟨x', hx'⟩, hx's, hx_eq⟩
          change x' = x at hx_eq
          subst hx_eq
          obtain ⟨⟨a, ha⟩, ha_eq⟩ := hx's
          have hmem : QuotientGroup.mk (⟨x', hx'⟩ : H) ∈ (N.subgroupOf H).map (QuotientGroup.mk' KH) := by
            rw [← QuotientGroup.mk'_apply, ← ha_eq]
            exact Subtype.coe_prop _
          rw [Subgroup.mem_map] at hmem
          obtain ⟨⟨n, hnH⟩, hnN, hnq⟩ := hmem
          have hmk : (QuotientGroup.mk' KH (⟨n, hnH⟩⁻¹ * ⟨x', hx'⟩ : H) : H ⧸ KH) = 1 := by
            rw [map_mul, map_inv, hnq, QuotientGroup.mk'_apply, inv_mul_cancel]
          rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hmk
          have hxn : n⁻¹ * x' ∈ KG := hmk
          have hx_eq : x' = n * (n⁻¹ * x') := by group
          rw [hx_eq]
          exact N.mul_mem hnN (hKN hxn)
        · intro hxN
          refine ⟨⟨x, hNH hxN⟩, ?_, rfl⟩
          let q : (N.subgroupOf H).map (QuotientGroup.mk' KH) :=
            ⟨QuotientGroup.mk ⟨x, hNH hxN⟩, Subgroup.mem_map_of_mem _ hxN⟩
          refine ⟨πG q.1, ?_⟩
          let eNbar := MulEquiv.ofBijective
            (πG.comp ((N.subgroupOf H).map (QuotientGroup.mk' KH)).subtype)
            (hNbar_bij N hN_map hN_comap)
          change (eNbar.symm (πG q.1)).1 = q.1
          have h1 : eNbar.symm (eNbar q) = q := eNbar.symm_apply_apply q
          exact congrArg Subtype.val h1
      right_inv := fun ⟨s, hs⟩ => by
        ext ⟨a, ha⟩
        let N := ((s.range).comap (QuotientGroup.mk' KH)).map H.subtype
        have hN_map : N.map π = P.A := by
          ext b
          constructor
          · rintro ⟨x, ⟨⟨x', hx'⟩, _, rfl⟩, rfl⟩
            exact hx'
          · intro hb
            obtain ⟨⟨x, hxH⟩, hxs⟩ := QuotientGroup.mk'_surjective KH (s ⟨b, hb⟩)
            have hxN : x ∈ N := ⟨⟨x, hxH⟩, ⟨⟨b, hb⟩, hxs.symm⟩, rfl⟩
            have hπx : π x = b := by
              have h1 : πG (QuotientGroup.mk' KH ⟨x, hxH⟩) = (πG.comp s) ⟨b, hb⟩ := congrArg πG hxs
              have h2 : πG (QuotientGroup.mk' KH ⟨x, hxH⟩) = ⟨π x, hxH⟩ := rfl
              rw [h2, DFunLike.congr_fun hs ⟨b, hb⟩] at h1
              exact congrArg Subtype.val h1
            exact ⟨x, hxN, hπx⟩
        have hN_comap : N.comap ι = P.K := by
          ext z
          rw [Subgroup.mem_comap, Subgroup.coe_subtype]
          constructor
          · rintro ⟨⟨x', hx'⟩, ⟨b, hb⟩, hxeq⟩
            have hzx : x' = z.1 := hxeq
            subst hzx
            have hπz : π z.1 = 1 := (QuotientGroup.eq_one_iff _).mpr z.2
            have hb1 : b = 1 := by
              have h1 : (πG.comp s) b = πG ((QuotientGroup.mk' KH) ⟨z.1, hx'⟩) := congrArg πG hb
              have h2 : πG ((QuotientGroup.mk' KH) ⟨z.1, hx'⟩) = ⟨π z.1, hx'⟩ := rfl
              rw [DFunLike.congr_fun hs b, h2] at h1
              have h1' : (b : G ⧸ Subgroup.center G) = π z.1 := congrArg Subtype.val h1
              exact Subtype.ext (h1'.trans hπz)
            subst hb1
            rw [map_one] at hb
            have hmem : (⟨z.1, hx'⟩ : H) ∈ KH :=
              (QuotientGroup.eq_one_iff _).mp (by rw [← QuotientGroup.mk'_apply]; exact hb.symm)
            rw [Subgroup.mem_subgroupOf, Subgroup.mem_map] at hmem
            obtain ⟨z', hz'K, hz'eq⟩ := hmem
            have : z' = z := Subtype.ext hz'eq
            rwa [← this]
          · intro hzK
            have hzH : z.1 ∈ H := by
              change π z.1 ∈ P.A
              rw [show π z.1 = 1 from (QuotientGroup.eq_one_iff _).mpr z.2]
              exact P.A.one_mem
            refine ⟨⟨z.1, hzH⟩, ⟨1, ?_⟩, rfl⟩
            rw [map_one]
            symm
            rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
            exact Subgroup.mem_map_of_mem _ hzK
        let Nbar := (N.subgroupOf H).map (QuotientGroup.mk' KH)
        let eNbar := MulEquiv.ofBijective (πG.comp Nbar.subtype) (hNbar_bij N hN_map hN_comap)
        have hq_range : s ⟨a, ha⟩ ∈ Nbar := by
          obtain ⟨⟨x, hxH⟩, hxs⟩ := QuotientGroup.mk'_surjective KH (s ⟨a, ha⟩)
          have hxN : x ∈ N := ⟨⟨x, hxH⟩, ⟨⟨a, ha⟩, hxs.symm⟩, rfl⟩
          rw [← hxs]
          exact Subgroup.mem_map_of_mem _ hxN
        have heq : eNbar.symm ⟨a, ha⟩ = ⟨s ⟨a, ha⟩, hq_range⟩ := by
          apply eNbar.injective
          rw [eNbar.apply_symm_apply]
          exact (DFunLike.congr_fun hs ⟨a, ha⟩).symm
        change (eNbar.symm ⟨a, ha⟩).1 = s ⟨a, ha⟩
        exact congrArg Subtype.val heq }
  -- Step B: Multiplicative sections ≃ Additive sections
  let πG_add : Additive (H ⧸ KH) →+ Additive P.A :=
    { toFun := fun q => Additive.ofMul (πG q.toMul)
      map_zero' := congrArg Additive.ofMul (map_one πG)
      map_add' := fun a b => congrArg Additive.ofMul (map_mul πG a.toMul b.toMul) }
  let jG_add : Additive (Subgroup.center G ⧸ P.K) →+ Additive (H ⧸ KH) :=
    { toFun := fun q => Additive.ofMul (jG q.toMul)
      map_zero' := congrArg Additive.ofMul (map_one jG)
      map_add' := fun a b => congrArg Additive.ofMul (map_mul jG a.toMul b.toMul) }
  let eAddSec :
      { s : P.A →* (H ⧸ KH) // πG.comp s = MonoidHom.id P.A } ≃
        { s : Additive P.A →+ Additive (H ⧸ KH) //
          πG_add.comp s = AddMonoidHom.id (Additive P.A) } :=
    { toFun := fun ⟨s, hs⟩ =>
        ⟨{ toFun := fun a => Additive.ofMul (s a.toMul)
           map_zero' := congrArg Additive.ofMul (map_one s)
           map_add' := fun a b => congrArg Additive.ofMul (map_mul s a.toMul b.toMul) },
         AddMonoidHom.ext fun a =>
           congrArg Additive.ofMul (DFunLike.congr_fun hs a.toMul)⟩
      invFun := fun ⟨s, hs⟩ =>
        ⟨{ toFun := fun a => (s (Additive.ofMul a)).toMul
           map_one' := congrArg Additive.toMul (map_zero s)
           map_mul' := fun a b =>
             congrArg Additive.toMul (map_add s (Additive.ofMul a) (Additive.ofMul b)) },
         MonoidHom.ext fun a =>
           congrArg Additive.toMul (DFunLike.congr_fun hs (Additive.ofMul a))⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  -- Step C: Additive sections ≃ (Additive P.A →+ Additive (Z ⧸ P.K))
  let : Module.Projective ℤ (Additive P.A) := projective_additive_subgroup_quot hclass P.A
  have hjG_range_add : jG_add.range = πG_add.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change πG (jG y.toMul) = 1
      have h : jG y.toMul ∈ jG.range := ⟨y.toMul, rfl⟩
      rw [hjG_range] at h
      exact h
    · intro hx
      have hx' : x.toMul ∈ πG.ker := hx
      rw [← hjG_range] at hx'
      obtain ⟨y, hy⟩ := hx'
      exact ⟨Additive.ofMul y, congrArg Additive.ofMul hy⟩
  have hπG_add_surj : Function.Surjective πG_add := by
    intro a
    obtain ⟨x, hx⟩ := hπG_surj a.toMul
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩
  have hjG_add_inj : Function.Injective jG_add := by
    intro x y h
    exact Additive.toMul.injective (hjG_inj (congrArg Additive.toMul h))
  let eHom1 := sectionEquivHom πG_add hπG_add_surj jG_add hjG_add_inj hjG_range_add
  -- Step D: Additive P.A ≃+ P.A.toAddSubgroup and Additive (Z ⧸ P.K) ≃+ (Additive Z ⧸ P.K.toAddSubgroup)
  let eA : Additive P.A ≃+ P.A.toAddSubgroup :=
    { toFun := fun a => ⟨Additive.ofMul a.toMul.1, a.toMul.2⟩
      invFun := fun a => Additive.ofMul ⟨a.1.toMul, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  let eZK : Additive (Subgroup.center G ⧸ P.K) ≃+ (Additive (Subgroup.center G) ⧸ P.K.toAddSubgroup) :=
    { toFun := fun q =>
        QuotientGroup.lift P.K
          { toFun := fun z => Multiplicative.ofAdd (QuotientAddGroup.mk (Additive.ofMul z))
            map_one' := rfl
            map_mul' := fun _ _ => rfl }
          (fun z hz => by
            change Additive.ofMul z ∈ P.K.toAddSubgroup at hz
            rw [← QuotientAddGroup.eq_zero_iff] at hz
            exact congrArg Multiplicative.ofAdd hz) q.toMul |>.toAdd
      invFun := fun q =>
        QuotientAddGroup.lift P.K.toAddSubgroup
          { toFun := fun z => Additive.ofMul (QuotientGroup.mk z.toMul)
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
          (fun z hz => by
            change Additive.ofMul (QuotientGroup.mk z.toMul) = 0
            change z.toMul ∈ P.K at hz
            rw [← QuotientGroup.eq_one_iff] at hz
            exact congrArg Additive.ofMul hz) q
      left_inv := fun q => by
        induction q using Additive.rec with | ofMul qm =>
        induction qm using QuotientGroup.induction_on with | H z =>
        rfl
      right_inv := fun q => by
        induction q using QuotientAddGroup.induction_on with | H z =>
        rfl
      map_add' := fun q₁ q₂ => by
        induction q₁ using Additive.rec with | ofMul m₁ =>
        induction q₂ using Additive.rec with | ofMul m₂ =>
        induction m₁ using QuotientGroup.induction_on with | H z₁ =>
        induction m₂ using QuotientGroup.induction_on with | H z₂ =>
        rfl }
  let eHom2 :
      (Additive P.A →+ Additive (Subgroup.center G ⧸ P.K)) ≃
        (P.A.toAddSubgroup →+ (Additive (Subgroup.center G) ⧸ P.K.toAddSubgroup)) :=
    { toFun := fun φ => (eZK.toAddMonoidHom.comp φ).comp eA.symm.toAddMonoidHom
      invFun := fun ψ => (eZK.symm.toAddMonoidHom.comp ψ).comp eA.toAddMonoidHom
      left_inv := fun φ => AddMonoidHom.ext fun a => by
        dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        rw [eA.symm_apply_apply, eZK.symm_apply_apply]
      right_inv := fun ψ => AddMonoidHom.ext fun a => by
        dsimp only [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
        rw [eA.apply_symm_apply, eZK.apply_symm_apply] }
  exact eSec.trans (eAddSec.trans (eHom1.trans eHom2))

private lemma lieLift_exists {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    (I : LieIdeal ℤ (AssocLieRing G hclass))
    (hA : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A)
    (a : P.A.toAddSubgroup) : ∃ u ∈ I, u.quot = a.1 := by
  have ha : a.1 ∈ P.A.toAddSubgroup := a.2
  have hA' : I.toSubmodule.toAddSubgroup.map (quotProj hclass) = P.A.toAddSubgroup := by
    rw [← hA]
    exact (Subgroup.toAddSubgroup.apply_symm_apply _).symm
  have ha' : a.1 ∈ I.toSubmodule.toAddSubgroup.map (quotProj hclass) := by
    rw [hA']
    exact ha
  rw [AddSubgroup.mem_map] at ha'
  obtain ⟨u, huI, huq⟩ := ha'
  exact ⟨u, huI, huq⟩

private lemma assocLieRing_sub_eq_centIncl {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) {u₁ u₂ : AssocLieRing G hclass}
    (hq : u₁.quot = u₂.quot) :
    u₁ - u₂ = centIncl hclass (u₁.cent - u₂.cent) := by
  cases u₁ with | mk q₁ c₁ =>
  cases u₂ with | mk q₂ c₂ =>
  dsimp only at hq
  subst hq
  have hsub : (AssocLieRing.mk q₁ c₁ : AssocLieRing G hclass) - AssocLieRing.mk q₁ c₂ =
      AssocLieRing.mk (q₁ - q₁) (c₁ - c₂) := by
    rw [sub_eq_add_neg, sub_eq_add_neg q₁, sub_eq_add_neg c₁]
    rfl
  have h1 : (AssocLieRing.mk (q₁ - q₁) (c₁ - c₂) : AssocLieRing G hclass) =
      AssocLieRing.mk 0 (c₁ - c₂) :=
    congrArg (fun q => (AssocLieRing.mk q (c₁ - c₂) : AssocLieRing G hclass)) (sub_self q₁)
  have h2 : (AssocLieRing.mk 0 (c₁ - c₂) : AssocLieRing G hclass) = centIncl hclass (c₁ - c₂) :=
    (centIncl_apply hclass (c₁ - c₂)).symm
  exact hsub.trans (h1.trans h2)

private lemma lieIdeal_cent_eq_of_quot_eq {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    [IsAddCommutative (Additive (Subgroup.center G))]
    (I : LieIdeal ℤ (AssocLieRing G hclass))
    (hK : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K)
    {u₁ u₂ : AssocLieRing G hclass} (hu₁ : u₁ ∈ I) (hu₂ : u₂ ∈ I) (hq : u₁.quot = u₂.quot) :
    QuotientAddGroup.mk' P.K.toAddSubgroup u₁.cent =
      QuotientAddGroup.mk' P.K.toAddSubgroup u₂.cent := by
  have hsub : u₁ - u₂ ∈ I := I.sub_mem hu₁ hu₂
  rw [assocLieRing_sub_eq_centIncl hclass hq] at hsub
  have hK' : I.toSubmodule.toAddSubgroup.comap (centIncl hclass) = P.K.toAddSubgroup := by
    rw [← hK]
    exact (Subgroup.toAddSubgroup.apply_symm_apply _).symm
  have hmemK : u₁.cent - u₂.cent ∈ P.K.toAddSubgroup := by
    rw [← hK']
    exact hsub
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq]
  have hneg : -u₁.cent + u₂.cent = -(u₁.cent - u₂.cent) := by
    rw [neg_sub, sub_eq_add_neg, add_comm]
  rw [hneg]
  exact P.K.toAddSubgroup.neg_mem hmemK

private noncomputable def lieToHom {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))]
    (I : LieIdeal ℤ (AssocLieRing G hclass))
    (hA : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A)
    (hK : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K) :
    P.A.toAddSubgroup →+ (Additive (Subgroup.center G) ⧸ P.K.toAddSubgroup) := by
  classical
  exact
    { toFun := fun a =>
        QuotientAddGroup.mk' P.K.toAddSubgroup (Classical.choose (lieLift_exists hclass P I hA a)).cent
      map_zero' := by
        apply lieIdeal_cent_eq_of_quot_eq hclass P I hK
          (Classical.choose_spec (lieLift_exists hclass P I hA 0)).1 I.zero_mem
        exact (Classical.choose_spec (lieLift_exists hclass P I hA 0)).2
      map_add' := fun a b => by
        let ua := Classical.choose (lieLift_exists hclass P I hA a)
        let ub := Classical.choose (lieLift_exists hclass P I hA b)
        let uab := Classical.choose (lieLift_exists hclass P I hA (a + b))
        have hua : ua ∈ I ∧ ua.quot = a.1 := Classical.choose_spec (lieLift_exists hclass P I hA a)
        have hub : ub ∈ I ∧ ub.quot = b.1 := Classical.choose_spec (lieLift_exists hclass P I hA b)
        have huab : uab ∈ I ∧ uab.quot = (a + b).1 :=
          Classical.choose_spec (lieLift_exists hclass P I hA (a + b))
        have hsum := lieIdeal_cent_eq_of_quot_eq hclass P I hK huab.1 (I.add_mem hua.1 hub.1) (by
          rw [huab.2]
          change a.1 + b.1 = ua.quot + ub.quot
          rw [hua.2, hub.2])
        rw [← map_add]
        exact hsum }

private lemma lieToHom_apply_of_mem {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))]
    (I : LieIdeal ℤ (AssocLieRing G hclass))
    (hA : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A)
    (hK : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K)
    {u : AssocLieRing G hclass} (huI : u ∈ I) (hq : u.quot ∈ P.A.toAddSubgroup) :
    lieToHom hclass P I hA hK ⟨u.quot, hq⟩ = QuotientAddGroup.mk' P.K.toAddSubgroup u.cent := by
  classical
  change QuotientAddGroup.mk' P.K.toAddSubgroup
      (Classical.choose (lieLift_exists hclass P I hA ⟨u.quot, hq⟩)).cent =
    QuotientAddGroup.mk' P.K.toAddSubgroup u.cent
  have hspec := Classical.choose_spec (lieLift_exists hclass P I hA ⟨u.quot, hq⟩)
  exact lieIdeal_cent_eq_of_quot_eq hclass P I hK hspec.1 huI hspec.2

private noncomputable def homToLie {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))]
    (φ : P.A.toAddSubgroup →+ (Additive (Subgroup.center G) ⧸ P.K.toAddSubgroup)) :
    { I : LieIdeal ℤ (AssocLieRing G hclass) //
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A ∧
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K } := by
  classical
  let L := AssocLieRing G hclass
  let A_add := P.A.toAddSubgroup
  let K_add := P.K.toAddSubgroup
  let mkZ : Additive (Subgroup.center G) →+ Additive (Subgroup.center G) ⧸ K_add :=
    QuotientAddGroup.mk' K_add
  let S : AddSubgroup L :=
    { carrier := { u : L | ∃ hq : u.quot ∈ A_add, mkZ u.cent = φ ⟨u.quot, hq⟩ }
      zero_mem' := ⟨A_add.zero_mem, by change mkZ 0 = φ 0; rw [map_zero, map_zero]⟩
      add_mem' := fun {u₁ u₂} ⟨hq₁, hφ₁⟩ ⟨hq₂, hφ₂⟩ =>
        ⟨A_add.add_mem hq₁ hq₂, by
          change mkZ (u₁.cent + u₂.cent) = φ (⟨u₁.quot, hq₁⟩ + ⟨u₂.quot, hq₂⟩)
          rw [map_add, map_add, hφ₁, hφ₂]⟩
      neg_mem' := fun {u} ⟨hq, hφ⟩ =>
        ⟨A_add.neg_mem hq, by
          change mkZ (-u.cent) = φ (-⟨u.quot, hq⟩)
          rw [map_neg, map_neg, hφ]⟩ }
  let I : LieIdeal ℤ L :=
    { AddSubgroup.toIntSubmodule S with
      lie_mem := fun {v u} ⟨hq, _⟩ => by
        change ⁅v, u⁆ ∈ S
        have hvq : (⁅v, u⁆ : AssocLieRing G hclass).quot =
            (0 : Additive (G ⧸ Subgroup.center G)) := rfl
        refine ⟨by rw [hvq]; exact A_add.zero_mem, ?_⟩
        have hzero_eq : (⟨⁅v, u⁆.quot, by rw [hvq]; exact A_add.zero_mem⟩ : A_add) = 0 :=
          Subtype.ext hvq
        rw [hzero_eq, map_zero]
        have hmemK : ⁅v, u⁆.cent ∈ K_add := by
          obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) v.quot.toMul
          obtain ⟨x, hx⟩ := QuotientGroup.mk'_surjective (Subgroup.center G) u.quot.toMul
          have hxA : QuotientGroup.mk' (Subgroup.center G) x ∈ P.A := by
            change Additive.ofMul (QuotientGroup.mk' (Subgroup.center G) x) ∈ A_add
            rw [hx]
            exact hq
          have hadm := P.hadm g x hxA
          have hce : ⁅v, u⁆.cent = Additive.ofMul (class2Comm hclass g x) := by
            change Additive.ofMul (class2QuotComm hclass v.quot.toMul u.quot.toMul) =
              Additive.ofMul (class2Comm hclass g x)
            rw [← hg, ← hx]
            rfl
          rw [hce]
          exact hadm
        exact (QuotientAddGroup.eq_zero_iff _).mpr hmemK }
  have hIA : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A := by
    apply Subgroup.toAddSubgroup.injective
    rw [Subgroup.toAddSubgroup.apply_symm_apply]
    ext q
    change q ∈ I.toSubmodule.toAddSubgroup.map (quotProj hclass) ↔ q ∈ A_add
    constructor
    · rintro ⟨u, huI, rfl⟩
      exact huI.1
    · intro hq
      obtain ⟨z, hz⟩ := QuotientAddGroup.mk'_surjective K_add (φ ⟨q, hq⟩)
      exact ⟨⟨q, z⟩, ⟨hq, by change QuotientAddGroup.mk' K_add z = φ ⟨q, hq⟩; exact hz⟩, rfl⟩
  have hmemI : ∀ u : L, u ∈ I.toSubmodule.toAddSubgroup ↔ ∃ hq : u.quot ∈ A_add, mkZ u.cent = φ ⟨u.quot, hq⟩ :=
    fun _ => Iff.rfl
  have hIK : Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K := by
    apply Subgroup.toAddSubgroup.injective
    rw [Subgroup.toAddSubgroup.apply_symm_apply]
    ext z
    rw [AddSubgroup.mem_comap, hmemI (centIncl hclass z), centIncl_apply hclass z]
    constructor
    · rintro ⟨hq, hz⟩
      have h0 : (⟨0, hq⟩ : A_add) = 0 := rfl
      rw [h0, map_zero] at hz
      dsimp only [mkZ] at hz
      rw [QuotientAddGroup.mk'_apply] at hz
      exact (QuotientAddGroup.eq_zero_iff _).mp hz
    · intro hz
      refine ⟨A_add.zero_mem, ?_⟩
      have h0 : (⟨0, A_add.zero_mem⟩ : A_add) = 0 := rfl
      rw [h0, map_zero]
      dsimp only [mkZ]
      rw [QuotientAddGroup.mk'_apply]
      exact (QuotientAddGroup.eq_zero_iff _).mpr hz
  exact ⟨I, hIA, hIK⟩

private noncomputable def lieFiberEquivHom {G : Type*} [Group G] [Group.IsNilpotent G]
    (hclass : Group.nilpotencyClass G ≤ 2) (P : AdmissiblePair G hclass)
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))] :
    { I : LieIdeal ℤ (AssocLieRing G hclass) //
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A ∧
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K } ≃
      (P.A.toAddSubgroup →+ (Additive (Subgroup.center G) ⧸ P.K.toAddSubgroup)) :=
  { toFun := fun I => lieToHom hclass P I.1 I.2.1 I.2.2
    invFun := fun φ => homToLie hclass P φ
    left_inv := fun ⟨I, hA, hK⟩ => by
      apply Subtype.ext
      apply LieSubmodule.toSubmodule_injective
      apply Submodule.toAddSubgroup_injective
      ext u
      change (∃ hq : u.quot ∈ P.A.toAddSubgroup,
        QuotientAddGroup.mk' P.K.toAddSubgroup u.cent = lieToHom hclass P I hA hK ⟨u.quot, hq⟩) ↔ u ∈ I
      have hA' : I.toSubmodule.toAddSubgroup.map (quotProj hclass) = P.A.toAddSubgroup := by
        rw [← hA]; exact (Subgroup.toAddSubgroup.apply_symm_apply _).symm
      have hK' : I.toSubmodule.toAddSubgroup.comap (centIncl hclass) = P.K.toAddSubgroup := by
        rw [← hK]; exact (Subgroup.toAddSubgroup.apply_symm_apply _).symm
      constructor
      · rintro ⟨hq, hφ⟩
        obtain ⟨ua, huaI, huaq⟩ := lieLift_exists hclass P I hA ⟨u.quot, hq⟩
        have hmk : QuotientAddGroup.mk' P.K.toAddSubgroup u.cent =
            QuotientAddGroup.mk' P.K.toAddSubgroup ua.cent := by
          rw [hφ]
          have heq : (⟨u.quot, hq⟩ : P.A.toAddSubgroup) = ⟨ua.quot, huaq ▸ hq⟩ :=
            Subtype.ext huaq.symm
          rw [heq]
          exact lieToHom_apply_of_mem hclass P I hA hK huaI (huaq ▸ hq)
        have hsub_K : u.cent - ua.cent ∈ P.K.toAddSubgroup := by
          rw [← QuotientAddGroup.eq_zero_iff]
          change QuotientAddGroup.mk' P.K.toAddSubgroup (u.cent - ua.cent) = 0
          rw [map_sub, hmk, sub_self]
        have hsub_I : u - ua ∈ I := by
          change u - ua ∈ I.toSubmodule.toAddSubgroup
          rw [assocLieRing_sub_eq_centIncl hclass huaq.symm]
          change u.cent - ua.cent ∈ I.toSubmodule.toAddSubgroup.comap (centIncl hclass)
          rw [hK']
          exact hsub_K
        have hu_eq : u = (u - ua) + ua := by abel
        rw [hu_eq]
        exact I.add_mem hsub_I huaI
      · intro huI
        have hq : u.quot ∈ P.A.toAddSubgroup := by
          rw [← hA']
          exact AddSubgroup.mem_map_of_mem _ huI
        exact ⟨hq, (lieToHom_apply_of_mem hclass P I hA hK huI hq).symm⟩
    right_inv := fun φ => by
      ext a
      let res := homToLie hclass P φ
      obtain ⟨ua, huaI, huaq⟩ := lieLift_exists hclass P res.1 res.2.1 a
      have h1 := lieToHom_apply_of_mem hclass P res.1 res.2.1 res.2.2 huaI (huaq ▸ a.2)
      have heq : (⟨ua.quot, huaq ▸ a.2⟩ : P.A.toAddSubgroup) = a := Subtype.ext huaq
      rw [heq] at h1
      change lieToHom hclass P res.1 res.2.1 res.2.2 a = φ a
      rw [h1]
      obtain ⟨hq, hφ⟩ := huaI
      exact hφ.trans (congrArg φ (Subtype.ext huaq)) }

private noncomputable def fiberEquiv {G : Type*} [Group G] [Group.FG G] [IsMulTorsionFree G]
    [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G ≤ 2)
    [IsMulCommutative (G ⧸ Subgroup.center G)] [IsMulCommutative (Subgroup.center G)]
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))]
    (P : AdmissiblePair G hclass) :
    { N : Subgroup G // N.Normal ∧ N.map (QuotientGroup.mk' (Subgroup.center G)) = P.A ∧
        N.comap (Subgroup.center G).subtype = P.K } ≃
      { I : LieIdeal ℤ (AssocLieRing G hclass) //
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.A ∧
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.K } :=
  (groupFiberEquivHom hclass P).trans (lieFiberEquivHom hclass P).symm

private lemma main_of_comm {G : Type*} [Group G] [Group.FG G] [IsMulTorsionFree G]
    [Group.IsNilpotent G] (hclass : Group.nilpotencyClass G ≤ 2)
    [IsMulCommutative (G ⧸ Subgroup.center G)] [IsMulCommutative (Subgroup.center G)]
    [IsAddCommutative (Additive (G ⧸ Subgroup.center G))]
    [IsAddCommutative (Additive (Subgroup.center G))]
    (p k : ℕ) :
    Nonempty
      ({ N : Subgroup G // N.Normal ∧ N.index = p ^ k } ≃
        { I : LieIdeal ℤ (AssocLieRing G hclass) //
          I.toSubmodule.toAddSubgroup.index = p ^ k }) := by
  classical
  let L := AssocLieRing G hclass
  let π := QuotientGroup.mk' (Subgroup.center G)
  let ι := (Subgroup.center G).subtype
  let Pair := { P : AdmissiblePair G hclass // P.K.index * P.A.index = p ^ k }
  have eGroup :
      { N : Subgroup G // N.Normal ∧ N.index = p ^ k } ≃
        Σ P : Pair, { N : Subgroup G // N.Normal ∧ N.map π = P.1.A ∧ N.comap ι = P.1.K } :=
    { toFun := fun ⟨N, hN_norm, hN_idx⟩ =>
        let P : AdmissiblePair G hclass := normalAdmissible hclass N
        have hP_idx : P.K.index * P.A.index = p ^ k := by
          rw [← hN_idx]
          exact normal_index_eq_comap_mul_map N
        ⟨⟨P, hP_idx⟩, ⟨N, hN_norm, rfl, rfl⟩⟩
      invFun := fun ⟨⟨P, hP_idx⟩, ⟨N, hN_norm, hNA, hNK⟩⟩ =>
        ⟨N, hN_norm, by
          rw [← normal_index_eq_comap_mul_map N, hNA, hNK, hP_idx]⟩
      left_inv := fun ⟨N, _, _⟩ => rfl
      right_inv := fun ⟨⟨P, _⟩, ⟨N, hN_norm, hNA, hNK⟩⟩ => by
        have hP : normalAdmissible hclass N = P := admissiblePair_ext hNA hNK
        cases hP
        rfl }
  have eLie :
      { I : LieIdeal ℤ L // I.toSubmodule.toAddSubgroup.index = p ^ k } ≃
        Σ P : Pair, { I : LieIdeal ℤ L //
          Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.1.A ∧
          Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.1.K } :=
    { toFun := fun ⟨I, hI_idx⟩ =>
        let P : AdmissiblePair G hclass := lieIdealAdmissible hclass I
        have hP_idx : P.K.index * P.A.index = p ^ k := by
          have h1 : P.K.index = (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)).index :=
            toAddSubgroup_symm_index _
          have h2 : P.A.index = (I.toSubmodule.toAddSubgroup.map (quotProj hclass)).index :=
            toAddSubgroup_symm_index _
          rw [h1, h2, lieIdeal_index_eq_comap_mul_map hclass I, hI_idx]
        ⟨⟨P, hP_idx⟩, ⟨I, rfl, rfl⟩⟩
      invFun := fun ⟨⟨P, hP_idx⟩, ⟨I, hIA, hIK⟩⟩ =>
        ⟨I, by
          dsimp only at hIA hIK
          have h1 : P.K.index = (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)).index := by
            rw [← hIK]
            exact toAddSubgroup_symm_index _
          have h2 : P.A.index = (I.toSubmodule.toAddSubgroup.map (quotProj hclass)).index := by
            rw [← hIA]
            exact toAddSubgroup_symm_index _
          rw [← lieIdeal_index_eq_comap_mul_map hclass I, ← h1, ← h2, hP_idx]⟩
      left_inv := fun ⟨I, _⟩ => rfl
      right_inv := fun ⟨⟨P, _⟩, ⟨I, hIA, hIK⟩⟩ => by
        have hP : lieIdealAdmissible hclass I = P := admissiblePair_ext hIA hIK
        cases hP
        rfl }
  have eFib : ∀ P : Pair,
      { N : Subgroup G // N.Normal ∧ N.map π = P.1.A ∧ N.comap ι = P.1.K } ≃
      { I : LieIdeal ℤ L //
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.map (quotProj hclass)) = P.1.A ∧
        Subgroup.toAddSubgroup.symm (I.toSubmodule.toAddSubgroup.comap (centIncl hclass)) = P.1.K } :=
    fun P => fiberEquiv hclass P.1
  exact ⟨eGroup.trans ((Equiv.sigmaCongrRight eFib).trans eLie.symm)⟩

end FiberEquivalences

end OMA.P_mo_221874

open OMA.S_mo_221874 OMA.P_mo_221874

theorem OMA.solution : type_of% @OMA.S_mo_221874.main := by
  intro G _ _ _ _ hclass p _ k
  have h1 : IsMulCommutative (G ⧸ Subgroup.center G) := isMulCommutative_quotCenter hclass
  have h2 : IsMulCommutative (Subgroup.center G) := isMulCommutative_center G
  have h3 : IsAddCommutative (Additive (G ⧸ Subgroup.center G)) := @isAddCommutative_additive _ _ h1
  have h4 : IsAddCommutative (Additive (Subgroup.center G)) := @isAddCommutative_additive _ _ h2
  exact @main_of_comm G _ _ _ _ hclass h1 h2 h3 h4 p k
