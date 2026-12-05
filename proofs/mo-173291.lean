import OMAStatements.S_mo_173291
import Mathlib
open Complex Set Filter Topology

private theorem logformula (z : ℂ) (hz : z.im ≠ 0) :
    (∫ t : ℝ in 0..1, (-z) / (1-z*t)) = log (1-z) := by
  have hs (t : ℝ) : 1-z*t ∈ slitPlane := by
    by_cases h : t = 0
    · simp [h]
    · right; simpa [mul_im] using mul_ne_zero hz h
  have hd : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s : ℝ => log (1-z*s)) ((-z)/(1-z*t)) t := by
    intro t ht
    have hh := ((hasDerivAt_log (hs t)).comp (t:ℂ) ((hasDerivAt_const (t:ℂ) (1:ℂ)).sub ((hasDerivAt_id (t:ℂ)).const_mul z))).comp_ofReal
    simpa [Function.comp_def, div_eq_mul_inv, mul_comm] using hh
  have hc : ContinuousOn (fun t : ℝ => (-z)/(1-z*t)) (uIcc 0 1) := by
    apply ContinuousOn.div <;> try fun_prop
    intro t ht
    exact slitPlane_ne_zero (hs t)
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_173291.main) := by
  intro h
  obtain ⟨r,hr,G,hG,hEq⟩ := h (fun _ => 1) (by simp) ⟨0,1, by norm_num, le_rfl, by intro x y; simp⟩ 0
  let a : ℝ := 1+r/2
  have hab : (a:ℂ) ∈ Metric.ball 1 r := by
    simpa [Metric.mem_ball, dist_eq_norm,a, abs_of_pos hr] using (show r/2 < r by linarith)
  have ha : (a:ℂ) ∈ Metric.ball 1 r \ {1} := ⟨hab, by change (a:ℂ) ≠ 1; rw [ofReal_ne_one]; dsimp [a]; linarith⟩
  have cont := hG.continuousOn.continuousAt ((Metric.isOpen_ball.sdiff isClosed_singleton).mem_nhds ha)
  let K : ℂ → ℂ := fun z => -z * G z
  have hK : ContinuousAt K (a:ℂ) := continuousAt_id.neg.mul cont
  have hf (z : ℂ) (hb : z ∈ Metric.ball 1 r) (hn : z.im ≠ 0) : K z = log (1-z) := by
    simp only [K,hEq z hb hn, Nat.zero_add,pow_one,ofReal_one,one_div]
    rw [← intervalIntegral.integral_const_mul]
    simpa [div_eq_mul_inv] using logformula z hn
  let p : ℝ → ℂ := fun t => a + t*I
  have hp : Tendsto p (𝓝 0) (𝓝 (a:ℂ)) := by
    have cp : Continuous p := by dsimp [p]; fun_prop
    simpa [p] using (cp.continuousAt (x := 0)).tendsto
  have hb := hp.eventually (Metric.isOpen_ball.mem_nhds hab)
  have hip : Tendsto (fun t => (K (p t)).im) (𝓝 0) (𝓝 (K a).im) := continuous_im.continuousAt.tendsto.comp (hK.tendsto.comp hp)
  have pi' (t : ℝ) : (p t).im = t := by simp [p,mul_im]
  have hi : (K a).im = 0 := by
    apply le_antisymm
    · apply le_of_tendsto (hip.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
      filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with t ht hbt
      change 0 < t at ht
      rw [hf _ hbt (by rw [pi']; linarith),log_im]
      apply le_of_lt; rw [arg_neg_iff]; simp [pi',ht]
    · apply ge_of_tendsto (hip.mono_left (nhdsWithin_le_nhds (s := Iio 0)))
      filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with t ht hbt
      change t < 0 at ht
      rw [hf _ hbt (by rw [pi']; linarith),log_im,arg_nonneg_iff]; simp [pi',ht.le]
  have he : exp (K a) = 1-a := by
    apply tendsto_nhds_unique_of_eventuallyEq (continuous_exp.continuousAt.tendsto.comp (hK.tendsto.comp (hp.mono_left (nhdsWithin_le_nhds (s := Ioi 0))))) (tendsto_const_nhds.sub (hp.mono_left nhdsWithin_le_nhds))
    filter_upwards [self_mem_nhdsWithin, hb.filter_mono nhdsWithin_le_nhds] with t ht hbt
    change 0 < t at ht
    change exp (K (p t)) = 1 - p t
    rw [hf _ hbt (by rw [pi']; linarith),exp_log]
    intro h0
    have hh := congrArg Complex.im h0
    simp [pi'] at hh
    linarith
  have hh := congrArg Complex.re he
  simp only [exp_re,hi,Real.cos_zero,mul_one,sub_re,one_re,ofReal_re] at hh
  dsimp [a] at hh
  linarith [Real.exp_pos (K (a:ℂ)).re]
