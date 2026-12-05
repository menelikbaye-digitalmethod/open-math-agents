import OMAStatements.S_mo_264683

open Filter Topology ContinuousLinearMap OMA.S_mo_264683
open scoped ENNReal

namespace OMA.X_mo_264683

private theorem compactAdjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (T : E →L[ℂ] E) (hT : IsCompactOperator T) :
    IsCompactOperator T.adjoint := by
  apply isClosed_setOfPred_isCompactOperator.closure_subset
  rw [Metric.mem_closure_iff]
  intro ε hε
  let K := closure (T '' Metric.closedBall (0 : E) 1)
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall 1
  obtain ⟨s, _, hs, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 4 by positivity)
  let W := Submodule.span ℂ s
  have : FiniteDimensional ℂ W := FiniteDimensional.span_of_finite ℂ hs
  let P := W.orthogonalProjectionOnto
  let Q := W.subtypeL.comp P
  let T₀ := W.subtypeL.comp (P.comp T)
  have hcompact : IsCompactOperator T₀.adjoint := by
    rw [show T₀.adjoint = (P.comp T).adjoint.comp W.subtypeL.adjoint from adjoint_comp _ _]
    have hid : IsCompactOperator (id : W → W) :=
      (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℂ)).mpr inferInstance
    exact (hid.comp_clm W.subtypeL.adjoint).clm_comp (P.comp T).adjoint
  refine ⟨T₀.adjoint, hcompact, ?_⟩
  have hclose : ‖T₀ - T‖ ≤ ε / 2 := by
    apply opNorm_le_of_unit_norm (by positivity)
    intro v hv
    have hz : T v ∈ K := subset_closure ⟨v, by simp [Metric.mem_closedBall, hv], rfl⟩
    obtain ⟨y, hy, hzy⟩ := by simpa only [Set.mem_iUnion] using hcover hz
    have hyW : y ∈ W := Submodule.subset_span hy
    have hQy : Q y = y := by
      simpa [Q, P] using congrArg Subtype.val (W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨y, hyW⟩)
    have hnorm : ‖Q (T v - y)‖ ≤ ‖T v - y‖ :=
      W.norm_orthogonalProjectionOnto_apply_le _
    have hd : ‖T v - y‖ < ε / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hzy
    change ‖Q (T v) - T v‖ ≤ _
    have he : Q (T v) - T v = Q (T v - y) - (T v - y) := by rw [map_sub, hQy]; abel
    rw [he]
    linarith [norm_sub_le (Q (T v - y)) (T v - y)]
  rw [dist_comm, dist_eq_norm, ← map_sub, LinearIsometryEquiv.norm_map]
  linarith

private theorem postSmall {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] (U : X → E ≃ₗᵢ[ℂ] E)
    (hU : Continuous (fun z : X × E => U z.1 z.2))
    (T : E →L[ℂ] E) (hT : IsCompactOperator T) (s : X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in 𝓝 s, ‖((U t : E →L[ℂ] E) - (U s : E →L[ℂ] E)).comp T‖ ≤ ε := by
  let K := closure (T '' Metric.closedBall (0 : E) 1)
  have hK : IsCompact K := hT.isCompact_closure_image_closedBall 1
  have hc : Continuous (fun z : X × E => ‖U z.1 z.2 - U s z.2‖) :=
    (hU.sub ((U s).continuous.comp continuous_snd)).norm
  have hloc : ∀ y ∈ K, ∀ᶠ z : X × E in 𝓝 (s, y), ‖U z.1 z.2 - U s z.2‖ < ε := by
    intro y _
    apply hc.continuousAt.eventually_lt continuousAt_const
    simpa using hε
  filter_upwards [hK.eventually_forall_of_forall_eventually
    (P := fun t y => ‖U t y - U s y‖ < ε) hloc] with t ht
  apply opNorm_le_of_unit_norm hε.le
  intro v hv
  exact (ht (T v) (subset_closure ⟨v, by simp [Metric.mem_closedBall, hv], rfl⟩)).le

end OMA.X_mo_264683

open OMA.X_mo_264683

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_264683.main := by
  intro G _ _ _ _ _ _ _ T hT
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  let U := regular G
  let A (s : G) : H G →L[ℂ] H G := U s
  let B (s : G) : H G →L[ℂ] H G := (U s).symm
  have hU : Continuous (fun z : G × H G => U z.1 z.2) := by
    change Continuous (fun z : G × H G => DomMulAct.mk z.1⁻¹ • z.2)
    exact (DomMulAct.continuous_mk.comp continuous_fst.inv).smul continuous_snd
  change Continuous (fun s : G => A s * T * B s)
  apply continuous_iff_continuousAt.mpr
  intro s
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hε₃ : 0 < ε / 3 := by positivity
  filter_upwards [postSmall U hU T hT s (ε / 3) hε₃,
    postSmall U hU T.adjoint (compactAdjoint T hT) s (ε / 3) hε₃] with t hleft hright
  change ‖(A t - A s) * T‖ ≤ ε / 3 at hleft
  change ‖(A t - A s) * T.adjoint‖ ≤ ε / 3 at hright
  have heq : A t * T * B t - A s * T * B s =
      ((A t - A s) * T) * B t + A s * (T * (B t - B s)) := by noncomm_ring
  have hright' : ‖T * (B t - B s)‖ ≤ ε / 3 := by
    calc
      ‖T * (B t - B s)‖ = ‖(T * (B t - B s)).adjoint‖ := (adjoint.norm_map _).symm
      _ = ‖(A t - A s) * T.adjoint‖ := by
        simp only [A, B, mul_def, adjoint_comp, map_sub,
          LinearIsometryEquiv.adjoint_eq_symm, LinearIsometryEquiv.symm_symm]
      _ ≤ ε / 3 := hright
  have hl : ‖((A t - A s) * T) * B t‖ ≤ ε / 3 := by
    simpa only [B, opNorm_mul_linearIsometryEquiv] using hleft
  have hr : ‖A s * (T * (B t - B s))‖ ≤ ε / 3 := by
    simpa only [A, opNorm_linearIsometryEquiv_mul] using hright'
  rw [dist_eq_norm, heq]
  linarith [norm_add_le (((A t - A s) * T) * B t) (A s * (T * (B t - B s)))]
