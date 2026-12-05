import OMAStatements.S_mo_269702
import Mathlib
open OMA.S_mo_269702 Filter Topology Complex
private noncomputable def c : ℂ := -1 + I
private noncomputable def a (t : ℝ) := Complex.exp (c * t)
private lemma da (t : ℝ) : HasDerivAt a (c * a t) t := by
  have h := ((Complex.hasDerivAt_exp (c * t)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).const_mul c)).comp_ofReal
  convert h using 1 <;> first | rfl | simp [a, mul_comm]
private lemma dna (t : ℝ) : deriv a t = c * a t := (da t).deriv
private lemma d2a (t : ℝ) : deriv (deriv a) t = c * (c * a t) := by
  rw [show deriv a = fun s => c * a s from funext dna]
  exact ((da t).const_mul c).deriv
private lemma an (t : ℝ) : ‖a t‖ = Real.exp (-t) := by simp [a, norm_exp, c, mul_re]
private lemma anz (t : ℝ) : a t ≠ 0 := exp_ne_zero _
private lemma cn : ‖c‖ ^ 2 = 2 := by rw [Complex.sq_norm]; norm_num [c,Complex.normSq_apply]
theorem OMA.solution : type_of% @OMA.S_mo_269702.main := by
  refine ⟨fun t => (0,a t), ?_, fun _ => rfl, ?_, ?_, ?_⟩
  · refine ⟨contDiff_const, ?_, ?_⟩
    · exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
    · intro t
      refine ⟨anz t, by simp, ?_⟩
      simp only [d2a, dna, deriv_const, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, mul_div_cancel_right₀ _ (anz t), norm_mul, mul_pow, cn, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]
      have h := Complex.mul_conj (a t)
      rw [← Complex.sq_norm] at h
      have hn : starRingEnd ℂ (a t) ≠ 0 := (map_ne_zero _).mpr (anz t)
      field_simp [hn]
      push_cast at *
      simp [c] at *
      ring_nf
      simp only [Complex.I_sq, neg_one_mul]
      rw [← h]
      ring
  · rintro ⟨T,hT,h⟩
    have hh := congrArg (fun q : ℂ × ℂ => ‖q.2‖) (h 0)
    simp only [zero_add, an, neg_zero, Real.exp_zero] at hh
    exact (ne_of_lt (Real.exp_lt_one_iff.mpr (by linarith))) hh
  · apply tendsto_const_nhds.prodMk_nhds
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Function.comp_def, an] using Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  · rintro ⟨u,hu⟩
    have dir (t : ℝ) : a t / (‖a t‖ : ℂ) = Complex.exp (t * I) := by
      rw [an, a, Complex.ofReal_exp, show c * (t : ℂ) = t * I + (-t : ℝ) by push_cast; unfold c; ring, Complex.exp_add]
      exact mul_div_cancel_right₀ _ (exp_ne_zero _)
    simp only [dir] at hu
    have hs (x : ℝ) : Tendsto (fun n : ℕ => 2 * Real.pi * n + x) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity))
    have hv (x : ℝ) : Complex.exp (x * I) ^ 2 = u := by
      have hl := hu.comp (hs x)
      have he (n : ℕ) : Complex.exp (((2 * Real.pi * n + x : ℝ) : ℂ) * I) = Complex.exp (x * I) := by
        push_cast
        rw [add_mul, Complex.exp_add]
        rw [show 2 * (Real.pi : ℂ) * n * I = (n : ℂ) * (2 * Real.pi * I) by ring, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I]
        simp
      simp only [Function.comp_def, he] at hl
      exact tendsto_nhds_unique tendsto_const_nhds hl
    have h0 := hv 0
    have h1 := hv (Real.pi / 2)
    simp at h0
    rw [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.I_sq] at h1
    rw [← h0] at h1
    norm_num at h1
