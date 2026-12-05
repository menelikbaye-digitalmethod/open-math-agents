import OMAStatements.S_mo_331047
import Mathlib

namespace MO331047

open OMA.S_mo_331047

lemma isUnit_or (a : ZMod 4) : IsUnit a ∨ IsUnit (1 - a) := by
  fin_cases a
  · right; exact isUnit_one
  · left; exact isUnit_one
  · right; show IsUnit (1 - 2 : ZMod 4); exact IsUnit.of_mul_eq_one 3 (by decide : (1 - 2 : ZMod 4) * 3 = 1)
  · left; show IsUnit (3 : ZMod 4); exact IsUnit.of_mul_eq_one 3 (by decide : (3 : ZMod 4) * 3 = 1)

instance instFact : Fact (1 < 4) := ⟨by norm_num⟩

instance instLocal : IsLocalRing (ZMod 4) := IsLocalRing.of_isUnit_or_isUnit_one_sub_self isUnit_or

lemma mem_max (r : ZMod 4) (h : r ∈ IsLocalRing.maximalIdeal (ZMod 4)) : r = 0 ∨ r = 2 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h
  fin_cases r
  · left; rfl
  · exact absurd isUnit_one h
  · right; rfl
  · exact absurd (show IsUnit (3 : ZMod 4) from IsUnit.of_mul_eq_one 3 (by decide : (3 : ZMod 4) * 3 = 1)) h

lemma depth_eq_zero {M : Type} [AddCommGroup M] [Module (ZMod 4) M]
    (hM : ∀ r ∈ IsLocalRing.maximalIdeal (ZMod 4), ¬ IsSMulRegular M r) :
    depth (ZMod 4) M = 0 := by
  unfold depth
  apply le_antisymm ?_ (by simp)
  refine iSup₂_le fun rs h => ?_
  cases rs with
  | nil => simp
  | cons r rs =>
    exfalso
    have h1 := h.1.toIsWeaklyRegular
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff] at h1
    exact hM r (h.2 r (by simp)) h1.1

lemma dim_eq : ringKrullDim (ZMod 4) = 0 := by
  rw [← ringKrullDimZero_iff_ringKrullDim_eq_zero]
  infer_instance

abbrev k := IsLocalRing.ResidueField (ZMod 4)

lemma smul_k (r : ZMod 4) (hr : r ∈ IsLocalRing.maximalIdeal (ZMod 4)) (x : k) : r • x = 0 := by
  rw [Algebra.smul_def]
  have : algebraMap (ZMod 4) k r = 0 := by
    rw [IsLocalRing.ResidueField.algebraMap_eq, IsLocalRing.residue_eq_zero_iff]; exact hr
  rw [this, zero_mul]

lemma not_reg_k : ∀ r ∈ IsLocalRing.maximalIdeal (ZMod 4), ¬ IsSMulRegular k r := by
  intro r hr hreg
  have h := hreg (a₁ := (1 : k)) (a₂ := 0) (by show r • (1 : k) = r • (0 : k); rw [smul_k r hr, smul_zero])
  exact one_ne_zero h

lemma not_reg_R : ∀ r ∈ IsLocalRing.maximalIdeal (ZMod 4), ¬ IsSMulRegular (ZMod 4) r := by
  intro r hr hreg
  have h := hreg (a₁ := (2 : ZMod 4)) (a₂ := 0) (by
    rcases mem_max r hr with rfl | rfl <;> decide)
  exact absurd h (by decide)

lemma two_mem : (2 : ZMod 4) ∈ IsLocalRing.maximalIdeal (ZMod 4) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro h
  obtain ⟨u, hu⟩ := h
  have h1 : (u : ZMod 4) * ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) = 1 := u.mul_inv
  rw [hu] at h1
  generalize ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) = v at h1
  fin_cases v <;> exact absurd h1 (by decide)

lemma not_proj : ¬ Module.Projective (ZMod 4) k := by
  intro hP
  have hF : Module.Free (ZMod 4) k := Module.free_of_flat_of_isLocalRing
  let b := Module.Free.chooseBasis (ZMod 4) k
  have hne : Nonempty (Module.Free.ChooseBasisIndex (ZMod 4) k) := by
    by_contra hc
    rw [not_nonempty_iff] at hc
    have : (1 : k) = 0 := b.repr.injective (Subsingleton.elim _ _)
    exact one_ne_zero this
  obtain ⟨i⟩ := hne
  have h1 : b.repr ((2 : ZMod 4) • b i) i = 2 := by simp
  rw [smul_k 2 two_mem, map_zero, Finsupp.zero_apply] at h1
  exact absurd h1 (by decide)

end MO331047

open OMA.S_mo_331047 MO331047 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_331047.main) := by
  intro h
  have hR : IsCohenMacaulayLocalRing (ZMod 4) :=
    ⟨inferInstance, inferInstance, inferInstance, by rw [depth_eq_zero not_reg_R, dim_eq]; rfl⟩
  have hk : IsMaximalCohenMacaulay (ZMod 4) k :=
    ⟨inferInstance, inferInstance, by rw [depth_eq_zero not_reg_k, dim_eq]; rfl⟩
  exact not_proj (h (ZMod 4) hR k hk)
