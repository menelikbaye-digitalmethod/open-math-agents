import OMAStatements.S_mo_271415
import Mathlib
open OMA.S_mo_271415 TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_271415.main := by
  intro R _ _ _ I hI
  constructor
  · intro hs
    obtain ⟨t, ht⟩ := hs 1
    have hu : ∃ (f : Module.Dual R I) (x : I), IsUnit (f x) := by
      by_contra! hn
      have hmem : pairing I t ∈ IsLocalRing.maximalIdeal R := by
        clear ht
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul f x => exact (IsLocalRing.mem_maximalIdeal _).2 (hn f x)
        | add a b ha hb => simpa using (IsLocalRing.maximalIdeal R).add_mem ha hb
      rw [ht] at hmem
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 hmem)
    obtain ⟨f,x,u,hu⟩ := hu
    refine ⟨x, le_antisymm ?_ ((Submodule.span_singleton_le_iff_mem _ _).2 x.property)⟩
    intro y hy
    let z : I := ⟨y,hy⟩
    have e : y • x = (x : R) • z := by ext; exact mul_comm _ _
    have ee := congrArg f e
    simp only [map_smul, smul_eq_mul] at ee
    apply Submodule.mem_span_singleton.2
    refine ⟨f z * ↑(u⁻¹), ?_⟩
    change (f z * ↑(u⁻¹)) * (x : R) = y
    rw [← hu] at ee
    calc
      _ = ((x : R) * f z) * ↑(u⁻¹) := by ring
      _ = _ := by rw [← ee, mul_assoc]; simp
  · rintro ⟨a,rfl⟩
    have ha : a ≠ 0 := by rintro rfl; simp at hI
    let g : R →ₗ[R] (Ideal.span {a} : Ideal R) := (LinearMap.toSpanSingleton R R a).codRestrict _ (fun r => Submodule.mem_span_singleton.2 ⟨r,rfl⟩)
    have hg : Function.Bijective g := by
      constructor
      · intro r s e
        have h : r * a = s * a := congrArg Subtype.val e
        exact mul_right_cancel₀ ha h
      · intro x
        obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.1 x.property
        exact ⟨r, Subtype.ext hr⟩
    let e := LinearEquiv.ofBijective g hg
    intro r
    refine ⟨e.symm.toLinearMap ⊗ₜ[R] e r, ?_⟩
    exact e.symm_apply_apply r
