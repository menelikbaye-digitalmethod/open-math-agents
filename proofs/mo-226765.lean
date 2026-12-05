import OMAStatements.S_mo_226765
import Mathlib
open Filter MeasureTheory Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_226765.main := by
  let b : ContDiffBump (1/2 : ℝ) := ⟨1/8, 1/4, by norm_num, by norm_num⟩
  have hs : ∀ {y : ℝ}, b y ≠ 0 → 1/4 < y ∧ y < 3/4 := by
    intro y hy
    have h := Function.mem_support.mpr hy
    rw [b.support_eq, Metric.mem_ball, Real.dist_eq, abs_lt] at h
    change -(1/4 : ℝ) < y - 1/2 ∧ y - 1/2 < 1/4 at h
    constructor <;> linarith
  have hd (m : ℕ) {y : ℝ} (hy : y ∉ Icc (1/4:ℝ) (3/4)) : iteratedDeriv m (b : ℝ → ℝ) y = 0 := by
    have he : (b : ℝ → ℝ) =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [isClosed_Icc.isOpen_compl.eventually_mem hy] with t ht
      by_contra hn
      exact ht ⟨(hs hn).1.le, (hs hn).2.le⟩
    simpa [iteratedDeriv_const] using (he.iteratedDeriv m).eq_of_nhds
  have hZ (n : ℤ) : b n = 0 := by
    by_contra hn
    obtain ⟨hl,hu⟩ := hs hn
    have h1 : (0 : ℝ) < n := by linarith
    have h2 : (n : ℝ) < 1 := by linarith
    have : (0:ℤ) < n := by exact_mod_cast h1
    have : n < 1 := by exact_mod_cast h2
    omega
  have h0 : b 0 = 0 := by simpa using hZ 0
  have h1 : b 1 = 0 := by simpa using hZ 1
  have hc : b (1/2) = 1 := b.one_of_mem_closedBall (by simpa using b.rIn_pos.le)
  have hp : 0 < ∫ t : ℝ, b t := b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero b.hasCompactSupport (fun _ => b.nonneg) (by rw [hc]; norm_num)
  have hi : (∫ t in (0:ℝ)..1, b t) = ∫ t : ℝ, b t := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro y hy
    by_contra hn
    obtain ⟨hl,hu⟩ := hs hn
    exact hy ⟨by linarith, by linarith⟩
  refine ⟨fun z _ => b z, fun _ => b.contDiff, ?_, ?_, ?_, ?_, ?_⟩
  · intro m
    have hcont := (b.contDiff (n := (m : ℕ∞))).continuous_iteratedDeriv m le_rfl
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1/4:ℝ)) (b := 3/4)).bddAbove_image hcont.abs.continuousOn
    refine ⟨max C 0, fun _ z => ?_⟩
    by_cases hz : z ∈ Icc (1/4:ℝ) (3/4)
    · exact (hC (mem_image_of_mem _ hz)).trans (le_max_left _ _)
    · simp [hd m hz]
  · intro m x
    constructor
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (3/4:ℝ)] with z hz
      simp [hd m (fun h => not_lt_of_ge h.2 hz)]
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_lt_atBot (1/4:ℝ)] with z hz
      simp [hd m (fun h => not_lt_of_ge h.1 hz)]
  · intro x
    simp [hZ]
  · intro x
    exact intervalIntegral_tendsto_integral (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport) tendsto_neg_atTop_atBot tendsto_id
  · intro x
    constructor
    · simpa [hZ] using hp.ne
    · have d0 (m : ℕ) := hd m (y := 0) (by norm_num [mem_Icc])
      have d1 (m : ℕ) := hd m (y := 1) (by norm_num [mem_Icc])
      simp only [h0,h1,d0,d1,sub_self,mul_zero,Finset.sum_const_zero,zero_div,add_zero,hi]
      intro hh
      exact hp.ne' (tendsto_nhds_unique tendsto_const_nhds hh)
