import OMAStatements.S_mo_279587
import Mathlib

namespace MO279587

open BoundedContinuousFunction OMA.S_mo_279587

abbrev X := ℕ →ᵇ ℂ

noncomputable def e (j : ℕ) : X :=
  ofNormedAddCommGroupDiscrete (fun n => if n = j then (1 : ℂ) else 0) 1
    (fun n => by split_ifs <;> simp)

@[simp] lemma e_apply (j n : ℕ) : e j n = if n = j then 1 else 0 := rfl

lemma norm_e (j : ℕ) : ‖e j‖ = 1 := by
  apply le_antisymm
  · exact (norm_le zero_le_one).2 fun n => by simp only [e_apply]; split_ifs <;> simp
  · have := norm_coe_le_norm (e j) j
    simpa using this

instance : Nontrivial X := ⟨⟨e 0, 0, fun h => by
  have := congrArg (fun f : X => f 0) h
  simp at this⟩⟩

lemma not_fd : ¬ FiniteDimensional ℂ X := by
  intro h
  have hli : LinearIndependent ℂ e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (evalCLM ℂ i) hg
    rw [map_sum, map_zero] at this
    simpa [hi] using this
  have : Finite ℕ := hli.finite
  exact not_finite ℕ

noncomputable def mulOp (c : ℕ → ℂ) (h : ∀ n, ‖c n‖ ≤ 2) : X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x => ofNormedAddCommGroupDiscrete (fun n => c n * x n) (2 * ‖x‖)
        (fun n => by
          rw [norm_mul]
          exact mul_le_mul (h n) (norm_coe_le_norm x n) (norm_nonneg _) zero_le_two)
      map_add' := fun x y => by ext n; simp [mul_add]
      map_smul' := fun a x => by ext n; simp; ring } 2
    (fun x => (norm_le (by positivity)).2 fun n => by
      show ‖c n * x n‖ ≤ 2 * ‖x‖
      rw [norm_mul]
      exact mul_le_mul (h n) (norm_coe_le_norm x n) (norm_nonneg _) zero_le_two)

@[simp] lemma mulOp_apply (c : ℕ → ℂ) (h : ∀ n, ‖c n‖ ≤ 2) (x : X) (n : ℕ) :
    mulOp c h x n = c n * x n := rfl

noncomputable def c₁ (n : ℕ) : ℂ := if n = 0 then 1 / 2 else 1
noncomputable def c₂ (n : ℕ) : ℂ := if n = 0 then 2 else 1

lemma hc₁ (n : ℕ) : ‖c₁ n‖ ≤ 2 := by unfold c₁; split_ifs <;> norm_num
lemma hc₂ (n : ℕ) : ‖c₂ n‖ ≤ 2 := by unfold c₂; split_ifs <;> norm_num

noncomputable def T : X ≃L[ℂ] X :=
  ContinuousLinearEquiv.equivOfInverse (mulOp c₁ hc₁) (mulOp c₂ hc₂)
    (fun x => by
      ext n; simp only [mulOp_apply, c₁, c₂]; split_ifs <;> ring)
    (fun x => by
      ext n; simp only [mulOp_apply, c₁, c₂]; split_ifs <;> ring)

lemma T_coe : (T : X →L[ℂ] X) = mulOp c₁ hc₁ := rfl
lemma Tsymm_coe : (T.symm : X →L[ℂ] X) = mulOp c₂ hc₂ := rfl

noncomputable def R (v : X) : X →L[ℂ] X := (evalCLM ℂ 0).smulRight v

lemma R_apply (v x : X) : R v x = x 0 • v := by simp [R]

lemma R_compact (v : X) : IsCompactOperator (R v) := by
  refine ⟨(fun t : ℂ => t • v) '' Metric.closedBall 0 1,
    (isCompact_closedBall 0 1).image (continuous_id.smul continuous_const), ?_⟩
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 one_pos) ?_
  intro x hx
  rw [Metric.mem_ball, dist_zero_right] at hx
  refine ⟨x 0, ?_, (R_apply v x).symm⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_coe_le_norm x 0).trans hx.le

lemma one_le (K : X →L[ℂ] X) (hK : IsCompactOperator K) : 1 ≤ ‖(1 : X →L[ℂ] X) - K‖ := by
  by_contra h
  push_neg at h
  let u := Units.oneSub ((1 : X →L[ℂ] X) - K) h
  have hu : (u : X →L[ℂ] X) = K := by simp [u, Units.oneSub]
  have h1 : (↑u⁻¹ : X →L[ℂ] X) * K = 1 := by rw [← hu]; exact u.inv_mul
  have hid : IsCompactOperator (ContinuousLinearMap.id ℂ X) := by
    have : ContinuousLinearMap.id ℂ X = (↑u⁻¹ : X →L[ℂ] X).comp K := h1.symm
    rw [this]
    exact hK.clm_comp _
  obtain ⟨S, hS, hS0⟩ := hid
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hS0
  have hsub : Metric.closedBall (0 : X) (r / 2) ⊆ S := fun x hx =>
    hball (Metric.closedBall_subset_ball (by linarith) hx)
  have hc : IsCompact (Metric.closedBall (0 : X) (r / 2)) :=
    hS.of_isClosed_subset Metric.isClosed_closedBall hsub
  exact not_fd (FiniteDimensional.of_isCompact_closedBall₀ ℂ (by linarith) hc)

lemma ess_eq (S : X →L[ℂ] X) (hS : IsCompactOperator ⇑(S - (1 : X →L[ℂ] X))) : essNorm S = 1 := by
  unfold essNorm
  apply le_antisymm
  · refine (ciInf_le ⟨0, ?_⟩ ⟨S - 1, hS⟩).trans_eq ?_
    · rintro _ ⟨K, rfl⟩; exact norm_nonneg _
    · simp
  · haveI : Nonempty {K : X →L[ℂ] X // IsCompactOperator K} := ⟨⟨0, isCompactOperator_zero⟩⟩
    refine le_ciInf fun K => ?_
    have : S - K.1 = 1 - (K.1 - (S - 1)) := by abel
    rw [this]
    exact one_le _ (K.2.sub hS)

lemma T_sub : (T : X →L[ℂ] X) - 1 = R ((-1 / 2 : ℂ) • e 0) := by
  ext x n
  rw [T_coe, ContinuousLinearMap.sub_apply, R_apply]
  by_cases hn : n = 0
  · subst hn; simp [c₁]; ring
  · simp [c₁, hn]

lemma Tsymm_sub : (T.symm : X →L[ℂ] X) - 1 = R (e 0) := by
  ext x n
  rw [Tsymm_coe, ContinuousLinearMap.sub_apply, R_apply]
  by_cases hn : n = 0
  · subst hn; simp [c₂]; ring
  · simp [c₂, hn]

lemma norm_T : ‖(T : X →L[ℂ] X)‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul, T_coe]
    refine (norm_le (norm_nonneg _)).2 fun n => ?_
    rw [mulOp_apply, norm_mul]
    have : ‖c₁ n‖ ≤ 1 := by unfold c₁; split_ifs <;> norm_num
    calc ‖c₁ n‖ * ‖x n‖ ≤ 1 * ‖x‖ :=
          mul_le_mul this (norm_coe_le_norm x n) (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _
  · have h1 := (T : X →L[ℂ] X).le_opNorm (e 1)
    rw [norm_e, mul_one] at h1
    have key : (T : X →L[ℂ] X) (e 1) 1 = 1 := by rw [T_coe, mulOp_apply]; simp [c₁]
    calc (1 : ℝ) = ‖(T : X →L[ℂ] X) (e 1) 1‖ := by rw [key]; simp
      _ ≤ ‖(T : X →L[ℂ] X) (e 1)‖ := norm_coe_le_norm _ _
      _ ≤ _ := h1

lemma norm_Tsymm : 2 ≤ ‖(T.symm : X →L[ℂ] X)‖ := by
  have h1 := (T.symm : X →L[ℂ] X).le_opNorm (e 0)
  rw [norm_e, mul_one] at h1
  have key : (T.symm : X →L[ℂ] X) (e 0) 0 = 2 := by rw [Tsymm_coe, mulOp_apply]; simp [c₂]
  calc (2 : ℝ) = ‖(T.symm : X →L[ℂ] X) (e 0) 0‖ := by rw [key]; simp
    _ ≤ ‖(T.symm : X →L[ℂ] X) (e 0)‖ := norm_coe_le_norm _ _
    _ ≤ _ := h1

theorem disproof : ¬ (type_of% @OMA.S_mo_279587.main) := by
  intro h
  have hT : essNorm (T : X →L[ℂ] X) = ‖(T : X →L[ℂ] X)‖ := by
    rw [norm_T]; exact ess_eq _ (by rw [T_sub]; exact R_compact _)
  have := h X not_fd T hT
  rw [ess_eq _ (by rw [Tsymm_sub]; exact R_compact _)] at this
  have h2 := norm_Tsymm
  linarith

end MO279587

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_279587.main) := MO279587.disproof
