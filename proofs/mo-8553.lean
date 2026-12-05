import OMAStatements.S_mo_8553

namespace OMA.S_mo_8553

private theorem finest_has_seminorms (E : Type*) [AddCommGroup E] [Module ℝ E] :
    letI := finest E
    WithSeminorms (fun p : Seminorm ℝ E => p) := by
  let : TopologicalSpace E := finest E
  exact ⟨rfl⟩

private theorem all_continuous {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] [t : TopologicalSpace F]
    {ι : Type*} {p : SeminormFamily ℝ F ι} (hp : WithSeminorms p) (f : E →ₗ[ℝ] F) :
    @Continuous E F (finest E) t f := by
  let : TopologicalSpace E := finest E
  let : IsTopologicalAddGroup E := (finest_has_seminorms E).topologicalAddGroup
  apply WithSeminorms.continuous_of_continuous_comp hp f
  intro i
  exact (finest_has_seminorms E).continuous_seminorm ((p i).comp f)

private theorem all_structures (E : Type*) [AddCommGroup E] [Module ℝ E] :
    letI := finest E
    IsTopologicalAddGroup E ∧ ContinuousSMul ℝ E ∧ LocallyConvexSpace ℝ E ∧ T2Space E := by
  let : TopologicalSpace E := finest E
  have hp := finest_has_seminorms E
  let : IsTopologicalAddGroup E := hp.topologicalAddGroup
  have h1 : T1Space E := hp.T1_of_separating fun x hx => by
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hx
    refine ⟨(normSeminorm ℝ ℝ).comp f, ?_⟩
    simp [Seminorm.comp_apply, hf]
  let : T1Space E := h1
  exact ⟨inferInstance, hp.continuousSMul, hp.toLocallyConvexSpace, inferInstance⟩

private theorem comp_both
    (V W V' W' : Type*) [AddCommGroup V] [AddCommGroup W]
    [AddCommGroup V'] [AddCommGroup W'] [Module ℝ V] [Module ℝ W]
    [Module ℝ V'] [Module ℝ W'] [TopologicalSpace V] [TopologicalSpace W]
    [TopologicalSpace V'] [TopologicalSpace W'] [IsTopologicalAddGroup W]
    [IsTopologicalAddGroup W'] [ContinuousSMul ℝ W] [ContinuousSMul ℝ W']
    (h : V' →L[ℝ] V) (g : W →L[ℝ] W') :
    @Continuous (V →L[ℝ] W) (V' →L[ℝ] W') (finest _) (finest _)
      (fun T => g.comp (T.comp h)) := by
  let f : (V →L[ℝ] W) →ₗ[ℝ] (V' →L[ℝ] W') :=
    { toFun := fun T => g.comp (T.comp h)
      map_add' := by intro A B; ext x; simp
      map_smul' := by intro a A; ext x; simp }
  exact all_continuous (t := finest (V' →L[ℝ] W')) (finest_has_seminorms _) f

private theorem opNorm_at_one (T : ℝ →L[ℝ] H) : ‖T‖ = ‖T 1‖ := by
  apply le_antisymm
  · apply T.opNorm_le_bound (norm_nonneg _)
    intro x
    have he : T x = x • T 1 := by rw [← map_smul, smul_eq_mul, mul_one]
    rw [he, norm_smul, mul_comm]
  · simpa using T.le_opNorm 1

private noncomputable def unitVector (j : ℕ) : H :=
  lp.single 2 j 1

private theorem units_independent : LinearIndependent ℝ unitVector := by
  rw [linearIndependent_iff']
  intro s g he i hi
  have h := congrArg (fun x : H => x i) he
  simp only [lp.coeFn_sum, lp.coeFn_smul, lp.coeFn_zero, Pi.zero_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, unitVector] at h
  simp only [lp.single_apply] at h
  rw [Finset.sum_eq_single i] at h
  · simpa using h
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj.symm, mul_zero]
  · intro hn
    exact (hn hi).elim

set_option maxHeartbeats 800000 in
private theorem unbounded_functional :
    ∃ f : H →ₗ[ℝ] ℝ, ¬ Continuous f := by
  let S := Submodule.span ℝ (Set.range unitVector)
  let b : Module.Basis ℕ ℝ S := Module.Basis.span units_independent
  let g : S →ₗ[ℝ] ℝ := b.constr ℝ fun j => (j : ℝ) + 1
  obtain ⟨f, hf⟩ := g.exists_extend
  have hvalues (j : ℕ) : f (unitVector j) = (j : ℝ) + 1 := by
    have hb : (b j : H) = unitVector j := Module.Basis.coe_span_apply units_independent j
    have h := DFunLike.congr_fun hf (b j)
    change f (b j : H) = g (b j) at h
    rw [hb] at h
    exact h.trans (Module.Basis.constr_basis b ℝ _ j)
  refine ⟨f, fun h => ?_⟩
  let F : H →L[ℝ] ℝ := ⟨f, h⟩
  obtain ⟨j, hj⟩ := exists_nat_gt ‖F‖
  have hnorm : ‖unitVector j‖ = 1 := by
    change ‖lp.single (E := fun _ : ℕ => ℝ) 2 j (1 : ℝ)‖ = 1
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one]
  have hval : F (unitVector j) = (j : ℝ) + 1 := hvalues j
  have hj' := F.le_opNorm (unitVector j)
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity), hnorm, mul_one] at hj'
  linarith

private theorem different_operator_topology :
    ∃ f : (ℝ →L[ℝ] H) →ₗ[ℝ] ℝ,
      @Continuous (ℝ →L[ℝ] H) ℝ (finest _) inferInstance f ∧ ¬ Continuous f := by
  obtain ⟨f, hf⟩ := unbounded_functional
  let ev : (ℝ →L[ℝ] H) →ₗ[ℝ] H :=
    { toFun := fun T => T 1
      map_add' := by intro A B; rfl
      map_smul' := by intro a A; rfl }
  let g := f.comp ev
  refine ⟨g, all_continuous (norm_withSeminorms ℝ ℝ) g, fun h => hf ?_⟩
  let s : H →L[ℝ] (ℝ →L[ℝ] H) :=
    ContinuousLinearMap.smulRightL ℝ ℝ H (ContinuousLinearMap.id ℝ ℝ)
  have he : (g : (ℝ →L[ℝ] H) → ℝ) ∘ s = f := by
    funext x
    change f ((1 : ℝ) • x) = f x
    rw [one_smul]
  rw [← he]
  exact h.comp s.continuous

end OMA.S_mo_8553

open OMA.S_mo_8553

theorem OMA.solution : type_of% @OMA.S_mo_8553.main := by
  refine ⟨fun E _ _ => all_structures E, ?_, ?_, opNorm_at_one, different_operator_topology⟩
  · intro E F _ _ _ _ t f
    let : TopologicalSpace F := t
    intro h
    let : PolynormableSpace ℝ F := h
    exact all_continuous (PolynormableSpace.withSeminorms ℝ F) f
  · intro V W V' W' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h g
    exact comp_both V W V' W' h g
