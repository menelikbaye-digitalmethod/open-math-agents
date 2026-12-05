import OMAStatements.S_arxiv_1902_03772
import Mathlib

open OMA.S_arxiv_1902_03772

theorem OMA.solution : type_of% @OMA.S_arxiv_1902_03772.main := by
  intro V W _ _ _ _ _ _ B load hinj
  let R := InnerProductSpace.toDual ℝ W
  let T : V →ₗ[ℝ] W := R.symm.toLinearEquiv.toLinearMap.comp B
  let b := R.symm load
  let K := LinearMap.range T
  have residual (v : V) : R.symm (load-B v) = b-T v := map_sub R.symm _ _
  have normR (v : V) : ‖load - B v‖ = ‖b - T v‖ := by
    rw [← residual, R.symm.norm_map]
  have proj (u : V) (φ : W) : mixed B load u φ ↔
      K.starProjection b = T u ∧ φ = b-T u := by
    have first : (∀ w : W, inner ℝ φ w + B u w = load w) ↔ φ = b - T u := by
      rw [← residual]
      constructor
      · intro h
        apply R.injective
        rw [R.apply_symm_apply]
        ext w
        exact eq_sub_of_add_eq (h w)
      · rintro rfl w
        rw [InnerProductSpace.toDual_symm_apply]
        simp
    unfold mixed
    rw [first]
    constructor
    · rintro ⟨rfl,hn⟩
      refine ⟨Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := K) ⟨u,rfl⟩ ?_,rfl⟩
      rintro _ ⟨v,rfl⟩
      rw [real_inner_comm]
      exact (InnerProductSpace.toDual_symm_apply).trans (hn v)
    · rintro ⟨hp,rfl⟩
      refine ⟨rfl, fun v => ?_⟩
      rw [← hp]
      have h := K.starProjection_inner_eq_zero b (T v) (show T v ∈ K from ⟨v,rfl⟩)
      rw [real_inner_comm] at h
      exact (InnerProductSpace.toDual_symm_apply (y := B v)).symm.trans h
  constructor
  · obtain ⟨u, hu⟩ : K.starProjection b ∈ LinearMap.range T :=
      (K.orthogonalProjectionOnto b).property
    refine ⟨⟨u,b-T u⟩,(proj ..).mpr ⟨hu.symm,rfl⟩,?_⟩
    rintro ⟨v,φ⟩ h
    obtain ⟨hv,hφ⟩ := (proj v φ).mp h
    have eq : v = u := hinj (R.symm.injective (hv.symm.trans hu.symm))
    subst v
    exact Prod.ext rfl hφ
  · intro u φ
    rw [proj, residual]
    simp only [normR]
    apply and_congr_left
    intro _
    have hu : T u ∈ K := ⟨u,rfl⟩
    have lb : BddBelow (Set.range (fun v : K => ‖b - (v:W)‖)) :=
      ⟨0, by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩
    constructor
    · intro h v
      rw [← h, Submodule.starProjection_minimal]
      exact ciInf_le lb (⟨T v,v,rfl⟩ : K)
    · intro h
      apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero hu
      apply (K.norm_eq_iInf_iff_inner_eq_zero hu).mp
      apply le_antisymm _ (ciInf_le lb (⟨T u,hu⟩ : K))
      apply le_ciInf
      rintro ⟨_,v,rfl⟩
      exact h v
