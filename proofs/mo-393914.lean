import OMAStatements.S_mo_393914
import Mathlib

namespace OMA.S_mo_393914.Proof

open Topology TopologicalSpace OMA.S_mo_393914 Filter

/-- The embedding into bounded continuous functions, as a `ℂ`-linear map. -/
noncomputable def Lc : Cc ℕ →ₗ[ℂ] BoundedContinuousFunction ℕ ℂ where
  toFun f := f.toBoundedContinuousFunction
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- The same map, as an `ℝ`-linear map. -/
noncomputable def Lr : Cc ℕ →ₗ[ℝ] BoundedContinuousFunction ℕ ℂ where
  toFun f := f.toBoundedContinuousFunction
  map_add' f g := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- The sup-norm topology on `C_c(ℕ)`. -/
noncomputable abbrev supTop : TopologicalSpace (Cc ℕ) :=
  induced (fun f : Cc ℕ => f.toBoundedContinuousFunction) inferInstance

lemma supTop_mem : finalTop ℕ ≤ supTop ∧
    @IsTopologicalAddGroup (Cc ℕ) supTop _ ∧
    @ContinuousSMul ℂ (Cc ℕ) _ _ supTop ∧
    @LocallyConvexSpace ℝ (Cc ℕ) _ _ _ _ supTop := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold finalTop
    refine iSup_le fun K => ?_
    rw [coinduced_le_iff_le_induced]
    unfold supTop
    rw [induced_compose]
    exact le_rfl
  · exact topologicalAddGroup_induced Lc
  · exact continuousSMul_induced Lc
  · exact LocallyConvexSpace.induced Lr

/-- Twice the indicator of the point `n`. -/
noncomputable def bump (n : ℕ) : Cc ℕ where
  toFun m := if m = n then 2 else 0
  continuous_toFun := continuous_of_discreteTopology
  hasCompactSupport' := by
    refine HasCompactSupport.intro (K := {n}) isCompact_singleton fun m hm => ?_
    simp only [Set.mem_singleton_iff] at hm
    simp [hm]

lemma bump_apply (n m : ℕ) : bump n m = if m = n then 2 else 0 := rfl

lemma bump_tendsto :
    Tendsto (fun n => ((bump n : Cc ℕ) : C(ℕ, ℂ))) atTop (𝓝 (0 : C(ℕ, ℂ))) := by
  rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn]
  intro K hK
  obtain ⟨N, hN⟩ := hK.finite_of_discrete.bddAbove
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_gt_atTop N] with n hn k hk
  have hkN : k ≤ N := hN hk
  have hne : k ≠ n := by omega
  have : ((bump n : Cc ℕ) : C(ℕ, ℂ)) k = 0 := by
    show bump n k = 0
    rw [bump_apply, if_neg hne]
  simp [this, hε]

end OMA.S_mo_393914.Proof

open Topology TopologicalSpace OMA.S_mo_393914 OMA.S_mo_393914.Proof Filter in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_393914.main) := by
  intro h
  have heq : limTop ℕ = coTop ℕ := h ℕ
  have hle : limTop ℕ ≤ supTop := sInf_le supTop_mem
  let U : Set (Cc ℕ) := {f | ‖f.toBoundedContinuousFunction‖ < 1}
  have hU : IsOpen[supTop] U := by
    have : U = (fun f : Cc ℕ => f.toBoundedContinuousFunction) ⁻¹' Metric.ball 0 1 := by
      ext f; simp [U]
    rw [this]
    exact isOpen_induced Metric.isOpen_ball
  have hU' : IsOpen[coTop ℕ] U := by
    rw [← heq]; exact hle U hU
  obtain ⟨V, hV, hVU⟩ := isOpen_induced_iff.1 hU'
  have h0 : (0 : C(ℕ, ℂ)) ∈ V := by
    have hz : (0 : Cc ℕ).toBoundedContinuousFunction = 0 := by ext x; rfl
    have : (0 : Cc ℕ) ∈ U := by
      show ‖(0 : Cc ℕ).toBoundedContinuousFunction‖ < 1
      rw [hz, norm_zero]; exact one_pos
    rw [← hVU] at this
    exact this
  have hev := bump_tendsto.eventually (hV.mem_nhds h0)
  obtain ⟨n, hn⟩ := hev.exists
  have hnU : bump n ∈ U := by rw [← hVU]; exact hn
  have h2 : ‖(bump n).toBoundedContinuousFunction n‖ ≤ ‖(bump n).toBoundedContinuousFunction‖ :=
    BoundedContinuousFunction.norm_coe_le_norm _ n
  have h3 : ‖(bump n).toBoundedContinuousFunction n‖ = 2 := by
    show ‖bump n n‖ = 2
    rw [bump_apply, if_pos rfl]; simp
  have h4 : ‖(bump n).toBoundedContinuousFunction‖ < 1 := hnU
  linarith
