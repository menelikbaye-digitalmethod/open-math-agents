import OMAStatements.S_mo_480564
import Mathlib

open scoped Manifold ContDiff
open Set

private abbrev B := Fin 1 → ℚ_[2]
private def U : TopologicalSpace.Opens B := ⟨(fun x : B => x 0) ⁻¹' Metric.ball 0 1, Metric.isOpen_ball.preimage (continuous_apply 0)⟩
private def proj : B ⊕ U → B := Sum.elim id Subtype.val

private lemma hu : IsClopen (U : Set B) := by
  exact (IsUltrametricDist.isClopen_ball (0 : ℚ_[2]) 1).preimage (continuous_apply 0)

private lemma hzero : (0 : B) ∈ U := by simp [U, Metric.mem_ball]
private lemma hone : (1 : B) ∉ U := by simp [U, Metric.mem_ball, dist_eq_norm]

private lemma analytic : ContMDiff (𝓘(ℚ_[2], B)) (𝓘(ℚ_[2], B)) ω proj := by
  exact contMDiff_id.sumElim contMDiff_subtype_val

private lemma cover : IsCoveringMap proj := by
  intro x
  by_cases hx : x ∈ U
  · let a : proj ⁻¹' ({x} : Set B) := ⟨Sum.inl x, rfl⟩
    let b : proj ⁻¹' ({x} : Set B) := ⟨Sum.inr ⟨x, hx⟩, rfl⟩
    have hd : DiscreteTopology (proj ⁻¹' ({x} : Set B)) := by
      have : Finite (proj ⁻¹' ({x} : Set B)) := by
        refine Finite.of_surjective (fun q : Bool => if q then a else b) ?_
        rintro ⟨y, hy⟩
        cases y with
        | inl y => have : y = x := hy; subst y; exact ⟨true, rfl⟩
        | inr y => have : y.val = x := hy; exact ⟨false, Subtype.ext (congrArg Sum.inr (Subtype.ext this.symm))⟩
      infer_instance
    refine ⟨hd, U, hx, hu.isOpen, hu.isOpen.preimage (continuous_id.sumElim continuous_subtype_val), ?_⟩
    let e : (proj ⁻¹' (U : Set B)) ≃ (U × (proj ⁻¹' ({x} : Set B))) :=
      { toFun := fun y => (⟨proj y.val, y.property⟩, y.val.elim (fun _ => a) (fun _ => b))
        invFun := fun q => ⟨q.2.val.elim (fun _ => Sum.inl q.1.val) (fun _ => Sum.inr q.1), by cases q.2.val <;> exact q.1.property⟩
        left_inv := by rintro ⟨y, hy⟩; cases y <;> rfl
        right_inv := by
          rintro ⟨z, ⟨y, hy⟩⟩
          cases y with
          | inl y => have : y = x := hy; subst y; rfl
          | inr y => have : y.val = x := hy; have he : y = (⟨x, hx⟩ : U) := Subtype.ext this; subst y; rfl }
    refine ⟨⟨e, ?_, ?_⟩, fun _ => rfl⟩
    · apply Continuous.prodMk
      · exact ((continuous_id.sumElim continuous_subtype_val).comp continuous_subtype_val).subtype_mk _
      · exact (continuous_const.sumElim continuous_const).comp continuous_subtype_val
    · letI := hd
      apply continuous_prod_of_discrete_right.mpr
      rintro ⟨y, hy⟩
      cases y with
      | inl y => exact (continuous_inl.comp continuous_subtype_val).subtype_mk _
      | inr y => exact continuous_inr.subtype_mk _
  · refine ⟨?_, (U : Set B)ᶜ, hx, hu.isClosed.isOpen_compl, hu.isClosed.isOpen_compl.preimage (continuous_id.sumElim continuous_subtype_val), ?_⟩
    · have : Subsingleton (proj ⁻¹' ({x} : Set B)) := by
        constructor
        rintro ⟨y, hy⟩ ⟨z, hz⟩
        cases y <;> cases z <;> first | exact (hx (hy ▸ ‹U›.property)).elim | exact (hx (hz ▸ ‹U›.property)).elim | exact Subtype.ext (congrArg Sum.inl (hy.trans hz.symm))
      infer_instance
    · let e : (proj ⁻¹' (U : Set B)ᶜ) ≃ (↥((U : Set B)ᶜ) × (proj ⁻¹' ({x} : Set B))) :=
        { toFun := fun y => (⟨proj y.val, y.property⟩, ⟨Sum.inl x, rfl⟩)
          invFun := fun q => ⟨Sum.inl q.1.val, q.1.property⟩
          left_inv := by rintro ⟨y, hy⟩; cases y with
                         | inl y => rfl
                         | inr y => exact (hy y.property).elim
          right_inv := by
            rintro ⟨z, ⟨y, hy⟩⟩
            cases y with
            | inl y => have : y = x := hy; subst y; rfl
            | inr y => exact (hx (hy ▸ y.property)).elim }
      exact ⟨⟨e, (((continuous_id.sumElim continuous_subtype_val).comp continuous_subtype_val).subtype_mk _).prodMk continuous_const,
        (continuous_inl.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩, fun _ => rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_480564.main) := by
  intro h
  obtain ⟨D, _, _, e, he⟩ := h 2 1 1 (B ⊕ U) proj analytic (fun x => ⟨Sum.inl x, rfl⟩) cover
  have hD (a b : D) : a = b := by
    have h1 (d : D) : e.symm (1, d) = Sum.inl 1 := by
      have hh : proj (e.symm (1, d)) = 1 := by rw [← he, e.apply_symm_apply]
      cases hy : e.symm (1, d) with
      | inl y => exact congrArg Sum.inl (by simpa [hy, proj] using hh)
      | inr y => exact (hone ((by simpa [hy, proj] using hh : y.val = 1) ▸ y.property)).elim
    exact congrArg Prod.snd (e.symm.injective ((h1 a).trans (h1 b).symm))
  have hfst : (e (Sum.inl 0)).1 = (e (Sum.inr ⟨0, hzero⟩)).1 := by
    calc
      (e (Sum.inl 0)).1 = proj (Sum.inl 0) := he _
      _ = 0 := rfl
      _ = proj (Sum.inr ⟨0, hzero⟩) := rfl
      _ = (e (Sum.inr ⟨0, hzero⟩)).1 := (he _).symm
  have hh : e (Sum.inl 0) = e (Sum.inr ⟨0, hzero⟩) := Prod.ext hfst (hD _ _)
  exact Sum.inl_ne_inr (e.injective hh)
