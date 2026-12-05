import OMAStatements.S_mo_334606

open Complex Filter Set
open scoped Topology

namespace OMA.S_mo_334606

private noncomputable def factor (z : ℂ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ)*I*(I+2*z))

private theorem theta_one (z : ℂ) : theta (z+1) = theta z :=
  jacobiTheta₂_add_left z I

private theorem theta_I (z : ℂ) : theta (z+I) = factor z * theta z :=
  jacobiTheta₂_add_left' z I

private theorem phi_I (z : ℂ) : phi (z+I) = -factor z * phi z := by
  unfold phi factor
  rw [show z+I+(1+I)/2 = (z+(1+I)/2)+I by ring, theta_I, factor]
  set p : ℂ := (↑Real.pi : ℂ)
  have he : (-p/4+I*p*(z+I)) + (-p*I*(I+2*(z+(1+I)/2))) =
      (-p*I*(I+2*z)) + (-p/4+I*p*z) + p*I*(-1) := by
    ring
  have hex : Complex.exp (p*I*(-1)) = -1 := by
    change Complex.exp ((Real.pi:ℂ)*I*(-1)) = -1
    rw [mul_neg_one, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  calc
    _ = -I * Complex.exp ((-p/4+I*p*(z+I)) + (-p*I*(I+2*(z+(1+I)/2)))) *
        theta (z+(1+I)/2) := by
      rw [Complex.exp_add (-p/4+I*p*(z+I)) (-p*I*(I+2*(z+(1+I)/2)))]
      ring
    _ = _ := by
      rw [he, Complex.exp_add _ (p*I*(-1)), hex,
        Complex.exp_add (-p*I*(I+2*z)) (-p/4+I*p*z)]
      ring

private theorem numerator_real (n : ℤ) (z : ℝ) :
    numerator (n:ℝ) z = numerator (n:ℝ) 0 := by
  let f (x : ℝ) : ℂ := Complex.log (theta x)
  have hperiod : Function.Periodic f 1 := by
    intro x
    simp [f, Complex.ofReal_add, theta_one]
  have hperiod' : Function.Periodic f (n:ℝ) := by
    simpa [zsmul_eq_mul] using hperiod.zsmul n
  have hmove := intervalIntegral.integral_comp_add_left (a := (0 : ℝ)) (b := (n:ℝ)) f z
  have he : (∫ x in (0 : ℝ)..(n:ℝ), f (z+x)) = ∫ x in (0 : ℝ)..(n:ℝ), f x := by
    rw [hmove, add_zero]
    simpa only [zero_add] using hperiod'.intervalIntegral_add_eq z 0
  unfold numerator
  simp only [zero_add, ← Complex.ofReal_add]
  exact congrArg (fun u : ℂ => Complex.exp (2/((n:ℝ):ℂ)*u)) he

private theorem combination_diff (b c a : ℂ) : Differentiable ℂ (combination b c a) := by
  have hθ : Differentiable ℂ theta := fun z => differentiableAt_jacobiTheta₂_fst z (by simp)
  have hφ : Differentiable ℂ phi := by
    unfold phi
    fun_prop (disch := assumption)
  unfold combination
  fun_prop (disch := assumption)

private theorem combination_I (n : ℤ) (b c z : ℂ) :
    combination b c n (z+I) = factor z ^ 2 * combination b c n z := by
  have hper : Function.Periodic factor (1:ℂ) := by
    intro w
    unfold factor
    rw [show -(Real.pi : ℂ)*I*(I+2*(w+1)) =
      (-(Real.pi : ℂ)*I*(I+2*w)) + -(2*(Real.pi : ℂ)*I) by ring,
      Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]
  have hper' : Function.Periodic factor (n:ℂ) := by
    simpa [zsmul_eq_mul] using hper.zsmul n
  unfold combination
  rw [show z+I+n = (z+n)+I by ring, theta_I, theta_I, phi_I, phi_I, hper' z]
  ring

private theorem real_identity_entire {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {C : ℂ} (h : ∀ t : ℝ, g t = C) : g = fun _ => C := by
  have han : AnalyticOnNhd ℂ g univ := fun z _ => hg.analyticAt z
  refine AnalyticOnNhd.eq_of_frequently_eq han analyticOnNhd_const (z₀ := (0:ℂ)) ?_
  let s (n : ℕ) : ℝ := 1/((n:ℝ)+1)
  have hs : Tendsto s atTop (𝓝 (0:ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have H := Complex.continuous_ofReal.continuousAt (x := (0:ℝ))
  have hs' : Tendsto (fun n => (s n : ℂ)) atTop (𝓝 (0:ℂ)) := by
    simpa [Function.comp_def] using H.tendsto.comp hs
  have hpun : Tendsto (fun n => (s n : ℂ)) atTop (𝓝[≠] (0:ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hs' ?_
    exact Eventually.of_forall fun n => by
      simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
      dsimp [s]
      positivity
  exact hpun.frequently (Eventually.of_forall (fun n => h (s n))).frequently

private theorem false_formula (n : ℤ) (b c : ℂ) :
    ¬ (∀ z : ℝ, numerator (n:ℝ) z = combination b c n z) := by
  intro h
  have H := real_identity_entire (combination_diff b c n)
    (fun z => (h z).symm.trans (numerator_real n z))
  have hI := combination_I n b c (0:ℂ)
  rw [zero_add, H] at hI
  simp only at hI
  have hn : numerator (n:ℝ) 0 ≠ 0 := Complex.exp_ne_zero _
  have hf : factor 0 ^ 2 = 1 := by
    apply mul_right_cancel₀ hn
    simpa only [one_mul] using hI.symm
  have hg : factor 0 = Complex.exp (Real.pi : ℂ) := by
    unfold factor
    rw [mul_zero, add_zero, mul_assoc, Complex.I_mul_I]
    ring_nf
  rw [hg, ← Complex.exp_nat_mul] at hf
  have hs : Complex.exp (2*(Real.pi : ℂ)) ≠ 1 := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_exp, ← Complex.ofReal_one]
    exact fun h => (Real.one_lt_exp_iff.mpr (by positivity : 0 < 2*Real.pi)).ne'
      (Complex.ofReal_injective h)
  exact hs (by simpa using hf)

end OMA.S_mo_334606

open OMA.S_mo_334606 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334606.main) := by
  intro h
  obtain ⟨A, hA⟩ := h 1 zero_lt_one
  exact false_formula 1 (thetaAtZero 1) A (fun x => by simpa using hA (x : ℂ))
