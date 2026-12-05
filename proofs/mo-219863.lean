import OMAStatements.S_mo_219863

open Filter Set Topology
open scoped UniformConvergence Pointwise

namespace OMA.S_mo_219863

variable {K Ω : Type*} [RCLike K]

private theorem uniformBasis :
    (𝓝 (0 : Ω →ᵤ K)).HasBasis (fun r : ℝ ↦ 0 < r)
      (fun r ↦ {f | ∀ ω, ‖UniformFun.toFun f ω‖ ≤ r}) := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using
    (UniformFun.hasBasis_nhds_zero_of_basis (α := Ω) (Metric.nhds_basis_closedBall (x := (0 : K))))

private theorem discontinuousOperations [Infinite Ω] :
    ¬ ContinuousSMul K (Ω →ᵤ K) ∧ ¬ ContinuousMul (Ω →ᵤ K) := by
  let e := Infinite.natEmbedding Ω
  let f : Ω →ᵤ K := UniformFun.ofFun (fun ω ↦ ((Function.invFun e ω : ℕ) : K))
  have hline : ¬ Continuous (fun c : K ↦ c • f) := by
    intro h
    have h0 := h.tendsto' 0 0 (zero_smul K f)
    have hev := h0.eventually ((uniformBasis (K := K) (Ω := Ω)).mem_of_mem (i := 1) one_pos)
    have hne : ∀ᶠ c : K in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
    obtain ⟨c, hc, hsmall⟩ := (hne.and (hev.filter_mono nhdsWithin_le_nhds :
      ∀ᶠ c in 𝓝[≠] (0 : K), ∀ ω, ‖UniformFun.toFun (c • f) ω‖ ≤ 1)).exists
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / ‖c‖)
    have hbig := hsmall (e n)
    change ‖c * ((Function.invFun e (e n) : ℕ) : K)‖ ≤ 1 at hbig
    rw [Function.leftInverse_invFun e.injective n, norm_mul, RCLike.norm_natCast] at hbig
    exact (not_lt_of_ge hbig) (by simpa [mul_comm] using (div_lt_iff₀ (norm_pos_iff.mpr hc)).mp hn)
  constructor
  · intro h
    exact hline (continuous_id.smul continuous_const)
  · intro h
    have hc : Continuous (fun c : K ↦ UniformFun.ofFun (fun _ : Ω ↦ c)) :=
      (UniformFun.lipschitzWith_ofFun_iff.mpr (fun _ ↦ LipschitzWith.id)).continuous
    exact hline (hc.mul (continuous_const (y := f)))

variable {A : Type*} [Ring A] [Algebra K A]

private def disk (F : A →ₐ[K] (Ω → K)) (r : ℝ) : Set A :=
  {a | ∀ ω, ‖F a ω‖ ≤ r}

private def uniformAddHom (F : A →ₐ[K] (Ω → K)) : A →+ (Ω →ᵤ K) :=
  { F.toAddMonoidHom with toFun := fun a ↦ UniformFun.ofFun (F a) }

private theorem smul_disk (F : A →ₐ[K] (Ω → K)) {c : K} (hc : c ≠ 0) :
    c • disk F 1 = disk F ‖c‖ := by
  ext a
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc]
  change (∀ ω, ‖F (c⁻¹ • a) ω‖ ≤ 1) ↔ ∀ ω, ‖F a ω‖ ≤ ‖c‖
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv]
  exact forall_congr' fun ω ↦ by
    rw [← div_eq_inv_mul, div_le_iff₀ (norm_pos_iff.mpr hc), one_mul]

variable [UniformSpace A] [ContinuousSMul K A]

private theorem diskBasis_iff (F : A →ₐ[K] (Ω → K)) :
    (𝓝 (0 : A)).HasBasis (fun r : ℝ ↦ 0 < r) (disk F) ↔
      disk F 1 ∈ 𝓝 0 ∧ Bornology.IsVonNBounded K (disk F 1) := by
  constructor
  · intro h
    refine ⟨h.mem_of_mem one_pos, h.isVonNBounded_iff.mpr ?_⟩
    intro r hr
    rw [absorbs_iff_eventually_nhds_zero (show 0 ∈ disk F r by simp [disk, hr.le])]
    have near : ∀ᶠ c : K in 𝓝 0, ‖c‖ < r := by
      filter_upwards [Metric.ball_mem_nhds (0 : K) hr] with c hc
      simpa only [Metric.mem_ball, dist_zero_right] using hc
    filter_upwards [near] with c hc a ha ω
    change ‖F (c • a) ω‖ ≤ r
    rw [map_smul, Pi.smul_apply, smul_eq_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg c) (ha ω)).trans hc.le
  · rintro ⟨hunit, hbounded⟩
    constructor
    intro V
    constructor
    · intro hV
      have hev := (hbounded hV).eventually_nhdsNE_zero
      have hne : ∀ᶠ c : K in 𝓝[≠] 0, c ≠ 0 := self_mem_nhdsWithin
      obtain ⟨c, hc, hmaps⟩ := (hne.and hev).exists
      refine ⟨‖c‖, norm_pos_iff.mpr hc, ?_⟩
      rw [← smul_disk F hc]
      exact Set.smul_set_subset_iff.mpr hmaps
    · rintro ⟨r, hr, hsub⟩
      apply mem_of_superset _ hsub
      have hc : (r : K) ≠ 0 := by exact_mod_cast hr.ne'
      have hn : ‖(r : K)‖ = r := RCLike.norm_of_nonneg hr.le
      rw [← hn, ← smul_disk F hc]
      exact (set_smul_mem_nhds_zero_iff hc).mpr hunit

variable [IsUniformAddGroup A]

private theorem inducing_iff_disk (F : A →ₐ[K] (Ω → K)) :
    IsInducing (uniformAddHom F) ↔
      disk F 1 ∈ 𝓝 0 ∧ Bornology.IsVonNBounded K (disk F 1) := by
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero, ← diskBasis_iff]
  have basis : ((𝓝 (0 : Ω →ᵤ K)).comap (uniformAddHom F)).HasBasis
      (fun r : ℝ ↦ 0 < r) (disk F) :=
    uniformBasis.comap (uniformAddHom F)
  exact ⟨fun h ↦ h ▸ basis, fun h ↦ h.eq_of_same_basis basis⟩

end OMA.S_mo_219863

open OMA.S_mo_219863 in
theorem OMA.solution : type_of% @OMA.S_mo_219863.main := by
  intro K Ω _
  refine ⟨inferInstance, fun _ ↦ discontinuousOperations, ?_⟩
  intro A _ _ _ _ _ _
  constructor
  · rintro ⟨F, hF⟩
    have h : IsInducing (uniformAddHom F) := hF.isEmbedding.isInducing
    have hcomplete := (AddMonoidHom.isUniformInducing_of_isInducing h).completeSpace
      hF.isClosed_range.isComplete
    exact ⟨hF.isEmbedding.t2Space, hcomplete, fun ω ↦ (Pi.evalAlgHom K (fun _ : Ω ↦ K) ω).comp F,
      (inducing_iff_disk F).mp h⟩
  · rintro ⟨hsep, hcomplete, χ, hunit, hbounded⟩
    let F : A →ₐ[K] (Ω → K) := AlgHom.pi χ
    have h := (inducing_iff_disk F).mpr ⟨hunit, hbounded⟩
    exact ⟨F, (AddMonoidHom.isUniformEmbedding_of_isEmbedding h.isEmbedding).isClosedEmbedding⟩
