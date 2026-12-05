import OMAStatements.S_mo_449468
import Mathlib
open MeasureTheory Filter Set Topology
open OMA.S_mo_449468
private abbrev V := Phase 3 1000
private noncomputable def Q (x : V) : ℝ := ‖x‖ ^ 2
private theorem hQ : ContDiff ℝ ⊤ Q := by
  exact contDiff_id.norm_sq ℝ
private theorem regQ (x : V) (hx : Q x = 1) : fderiv ℝ Q x ≠ 0 := by
  intro hz
  have he := (hasFDerivAt_id x).norm_sq.fderiv
  change fderiv ℝ Q x = _ at he
  rw [hz] at he
  have hv := congrArg (fun L : V →L[ℝ] ℝ => L x) he
  simp [real_inner_self_eq_norm_sq] at hv
  unfold Q at hx
  aesop
private theorem compactBand (c : ℝ) (hc : 0 < c) : IsCompact ((fun x : V => c * Q x) ⁻¹' Icc (c-1) (c+1)) := by
  apply (isCompact_closedBall (0:V) (2+1/c)).of_isClosed_subset
  · exact isClosed_Icc.preimage (continuous_const.mul hQ.continuous)
  · intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hh : c * ‖x‖ ^ 2 ≤ c+1 := hx.2
    have h2 : ‖x‖^2 ≤ (c+1)/c := (le_div_iff₀ hc).2 (by linarith)
    rw [add_div, div_self hc.ne'] at h2
    nlinarith [div_pos zero_lt_one hc, sq_nonneg (‖x‖-1)]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_449468.main) := by
  intro h
  let F := fun (c t : ℝ) => (∫ _x in (fun x : V => c * Q x) ⁻¹' Icc c (c+t), (1:ℝ) ∂volume) / t
  have allc (c : ℝ) (hc : 0 < c) : Tendsto (F c) (𝓝[>] 0) (𝓝 1) := by
    have reg (x : V) (hx : c * Q x = c) : fderiv ℝ (fun y : V => c * Q y) x ≠ 0 := by
      have h1 : Q x = 1 := by nlinarith
      rw [fderiv_const_mul (hQ.differentiable (by simp) x)]
      exact smul_ne_zero hc.ne' (regQ x h1)
    have hn : ((fun x : V => c * Q x) ⁻¹' {c}).Nonempty := by
      refine ⟨EuclideanSpace.single 0 1, ?_⟩
      change c * ‖EuclideanSpace.single (0 : Fin (2*3*1000)) (1:ℝ)‖^2 = c
      simp
    obtain ⟨μ, hp, _, hm⟩ := h 3 1000 (by decide) (by decide) (fun x : V => c * Q x) c (contDiff_const.mul hQ) hn reg ⟨1, zero_lt_one, compactBand c hc⟩
    letI := hp
    simpa [F] using hm (fun _ => 1) continuous_const ⟨1, by simp⟩
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 (2*0)) := tendsto_const_nhds.mul (tendsto_id.mono_left nhdsWithin_le_nhds)
      simpa only [mul_zero] using hh
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (by norm_num : (0:ℝ)<2) ht
  have h2 := (allc 2 (by norm_num)).comp ht
  have he (t : ℝ) : F 1 t = 2 * F 2 (2*t) := by
    have hs : ((fun x : V => (1:ℝ)*Q x) ⁻¹' Icc 1 (1+t)) = ((fun x : V => 2*Q x) ⁻¹' Icc 2 (2+2*t)) := by
      ext x
      change (1 ≤ 1*Q x ∧ 1*Q x ≤ 1+t) ↔ (2 ≤ 2*Q x ∧ 2*Q x ≤ 2+2*t)
      constructor <;> rintro ⟨ha,hb⟩ <;> constructor <;> linarith
    dsimp only [F]
    rw [hs]
    ring_nf
  have h3 : Tendsto (F 1) (𝓝[>] 0) (𝓝 (2*1)) := by
    rw [funext he]
    exact tendsto_const_nhds.mul h2
  have := tendsto_nhds_unique (allc 1 zero_lt_one) h3
  norm_num at this
