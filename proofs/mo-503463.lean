import OMAStatements.S_mo_503463
import Mathlib

namespace OMA.P_mo_503463

open Set PointedCone

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

private def principalFace (C : PointedCone ℝ V) (x : V) : PointedCone ℝ V where
  carrier := {y | y ∈ C ∧ ∃ a : ℝ, 0 ≤ a ∧ a • x - y ∈ C}
  zero_mem' := ⟨C.zero_mem, 0, le_rfl, by simpa using C.zero_mem⟩
  add_mem' := by
    rintro y z ⟨hy, a, ha, hay⟩ ⟨hz, b, hb, hbz⟩
    refine ⟨C.add_mem hy hz, a + b, add_nonneg ha hb, ?_⟩
    convert C.add_mem hay hbz using 1 <;> module
  smul_mem' := by
    rintro ⟨a, ha⟩ y ⟨hy, b, hb, hby⟩
    change a • y ∈ C ∧ ∃ t : ℝ, 0 ≤ t ∧ t • x - a • y ∈ C
    refine ⟨PointedCone.smul_mem C ha hy, a * b, mul_nonneg ha hb, ?_⟩
    rw [mul_smul, ← smul_sub]
    exact PointedCone.smul_mem C ha hby

private theorem principalFace_isFace (C : PointedCone ℝ V) (x : V) :
    (principalFace C x).IsFaceOf C := by
  apply PointedCone.IsFaceOf.of_mem_of_add_mem_left
  · exact fun _ hy => hy.1
  · rintro y z hy hz ⟨_, a, ha, h⟩
    refine ⟨hy, a, ha, ?_⟩
    convert C.add_mem h hz using 1 <;> module

private theorem mem_principalFace_self {C : PointedCone ℝ V} {x : V} (hx : x ∈ C) :
    x ∈ principalFace C x :=
  ⟨hx, 1, zero_le_one, by simpa using C.zero_mem⟩

private theorem principalFace_le {C : PointedCone ℝ V} {x z : V}
    (hzx : z ∈ principalFace C x) : principalFace C z ≤ principalFace C x := by
  obtain ⟨_, b, hb, hbx⟩ := hzx
  rintro y ⟨hy, a, ha, haz⟩
  refine ⟨hy, a * b, mul_nonneg ha hb, ?_⟩
  convert C.add_mem (PointedCone.smul_mem C ha hbx) haz using 1 <;> module

/-- The largest feasible subtraction leaves a vector whose face excludes the direction. -/
private theorem maximal_subtraction (C : PointedCone ℝ V)
    (hdual : ∀ x : V, x ∈ C ↔ ∀ φ : V →ₗ[ℝ] ℝ, (∀ y ∈ C, 0 ≤ φ y) → 0 ≤ φ x)
    (hpoint : ∀ x ∈ C, x ≠ 0 → -x ∉ C)
    {x y : V} (hx : x ∈ C) (hy : y ∈ C) (hy0 : y ≠ 0) :
    ∃ t : ℝ, 0 ≤ t ∧ x - t • y ∈ C ∧ y ∉ principalFace C (x - t • y) := by
  have hsep : ∃ φ : V →ₗ[ℝ] ℝ, (∀ w ∈ C, 0 ≤ φ w) ∧ 0 < φ y := by
    by_contra! hn
    apply hpoint y hy hy0
    refine (hdual (-y)).2 fun φ hφ => ?_
    rw [map_neg, neg_nonneg]
    exact hn φ hφ
  obtain ⟨φ, hφ, hφy⟩ := hsep
  let T : Set ℝ := {t | 0 ≤ t ∧ x - t • y ∈ C}
  have hT0 : (0 : ℝ) ∈ T := ⟨le_rfl, by simpa using hx⟩
  have hBdd : BddAbove T := by
    refine ⟨φ x / φ y, ?_⟩
    intro t ht
    have h := hφ _ ht.2
    rw [map_sub, map_smul, smul_eq_mul] at h
    exact (le_div_iff₀ hφy).2 (sub_nonneg.mp h)
  have hClosed : IsClosed T := by
    let Forms := {ψ : V →ₗ[ℝ] ℝ // ∀ w ∈ C, 0 ≤ ψ w}
    have heq : T = Ici 0 ∩ ⋂ ψ : Forms, {t : ℝ | 0 ≤ ψ.val x - t * ψ.val y} := by
      ext t
      simp only [T, Forms, mem_setOf_eq, mem_inter_iff, mem_Ici, mem_iInter,
        hdual (x - t • y), map_sub, map_smul, smul_eq_mul, Subtype.forall]
    rw [heq]
    exact isClosed_Ici.inter (isClosed_iInter fun ψ =>
      isClosed_le continuous_const (continuous_const.sub (continuous_id.mul continuous_const)))
  let t := sSup T
  have ht : t ∈ T := hClosed.csSup_mem ⟨0, hT0⟩ hBdd
  refine ⟨t, ht.1, ht.2, ?_⟩
  rintro ⟨_, b, hb, hbsub⟩
  let δ : ℝ := (b + 1)⁻¹
  have hb1 : 0 < b + 1 := by linarith
  have hδ : 0 < δ := inv_pos.mpr hb1
  have hzsub : (b + 1) • (x - t • y) - y ∈ C := by
    convert C.add_mem hbsub ht.2 using 1 <;> module
  have hnext : x - (t + δ) • y ∈ C := by
    have h := PointedCone.smul_mem C hδ.le hzsub
    have hmul : δ * (b + 1) = 1 := inv_mul_cancel₀ hb1.ne'
    rw [smul_sub, smul_smul, hmul, one_smul] at h
    simpa only [add_smul, sub_sub] using h
  have hle : t + δ ≤ t := le_csSup hBdd ⟨add_nonneg ht.1 hδ.le, hnext⟩
  linarith

theorem finitely_generated (C : PointedCone ℝ V)
    (hfinite : {F : PointedCone ℝ V | F.IsFaceOf C}.Finite)
    (hdual : ∀ x : V, x ∈ C ↔ ∀ φ : V →ₗ[ℝ] ℝ, (∀ y ∈ C, 0 ≤ φ y) → 0 ≤ φ x)
    (hpoint : ∀ x ∈ C, x ≠ 0 → -x ∉ C) :
    ∃ s : Finset V, PointedCone.hull ℝ (s : Set V) = C := by
  classical
  let Faces := {F : PointedCone ℝ V | F.IsFaceOf C}
  let Principal := {F : PointedCone ℝ V | ∃ x ∈ C, x ≠ 0 ∧ principalFace C x = F}
  have hpFinite : Principal.Finite := hfinite.subset (by
    rintro _ ⟨x, _, _, rfl⟩
    exact principalFace_isFace C x)
  letI : Fintype Principal := hpFinite.fintype
  letI : Fintype Faces := hfinite.fintype
  let representative (F : Principal) : V := Classical.choose F.property
  have hrep (F : Principal) :
      representative F ∈ C ∧ representative F ≠ 0 ∧ principalFace C (representative F) = F.val :=
    Classical.choose_spec F.property
  let s : Finset V := Finset.univ.image representative
  let H := PointedCone.hull ℝ (s : Set V)
  refine ⟨s, le_antisymm (Submodule.span_le.mpr ?_) ?_⟩
  · intro y hy
    obtain ⟨F, _, rfl⟩ := Finset.mem_image.mp (show y ∈ s from hy)
    exact (hrep F).1
  have hcover : ∀ (F : Faces) (x : V), x ∈ C → principalFace C x = F.val → x ∈ H := by
    intro F
    induction F using WellFoundedLT.induction with
    | ind F ih =>
      intro x hx hF
      by_cases hx0 : x = 0
      · rw [hx0]
        exact H.zero_mem
      let index : Principal := ⟨principalFace C x, x, hx, hx0, rfl⟩
      let y := representative index
      have hy : y ∈ C := (hrep index).1
      have hy0 : y ≠ 0 := (hrep index).2.1
      have hface : principalFace C y = principalFace C x := (hrep index).2.2
      have hyx : y ∈ principalFace C x := hface ▸ mem_principalFace_self hy
      obtain ⟨t, ht, hzC, hynot⟩ := maximal_subtraction C hdual hpoint hx hy hy0
      let z := x - t • y
      have hzx : z ∈ principalFace C x :=
        ⟨hzC, 1, zero_le_one, by simpa [z] using PointedCone.smul_mem C ht hy⟩
      have hlt : principalFace C z < F.val := by
        rw [← hF]
        exact lt_of_le_not_ge (principalFace_le hzx) (fun h => hynot (h hyx))
      have hz : z ∈ H :=
        ih ⟨principalFace C z, principalFace_isFace C z⟩ hlt z hzC rfl
      have hys : y ∈ s := Finset.mem_image.mpr ⟨index, Finset.mem_univ _, rfl⟩
      have hyH : y ∈ H := PointedCone.subset_hull (show y ∈ (s : Set V) from hys)
      simpa [z] using H.add_mem hz (PointedCone.smul_mem H ht hyH)
  exact fun x hx => hcover ⟨principalFace C x, principalFace_isFace C x⟩ x hx rfl

end OMA.P_mo_503463

theorem OMA.solution : type_of% @OMA.S_mo_503463.main := by
  intro V _ _ C hfinite hdual hpoint
  exact OMA.P_mo_503463.finitely_generated C hfinite hdual hpoint
