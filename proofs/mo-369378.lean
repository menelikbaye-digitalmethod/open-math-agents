import OMAStatements.S_mo_369378

open MeasureTheory Set Filter
open scoped ENNReal Topology

open OMA.S_mo_369378

private theorem term_hasDeriv (n : ℕ) (a z : ℂ) :
    HasDerivAt (term (n+1) a) (((n+1:ℕ):ℂ)*term n a z + a*term (n+1) a z) z := by
  have h₀ : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) (a*Complex.exp (a*z)) z := by
    have H := (Complex.hasDerivAt_exp (a*z)).comp z ((hasDerivAt_id' z).const_mul a)
    simpa only [Function.comp_def,mul_one,mul_comm] using H
  have h₁ := ((hasDerivAt_id' z).pow (n+1)).mul h₀
  unfold term
  convert h₁ using 1 <;> try rfl
  simp only [Nat.add_sub_cancel,Pi.pow_apply,mul_one]
  ring

private theorem primitive_hasDeriv {a : ℂ} (ha : a ≠ 0) (n : ℕ) (z : ℂ) :
    HasDerivAt (primitive a n) (term n a z) z := by
  induction n with
  | zero =>
    have he : HasDerivAt (fun z : ℂ => Complex.exp (a*z)) (a*Complex.exp (a*z)) z := by
      have H := (Complex.hasDerivAt_exp (a*z)).comp z ((hasDerivAt_id' z).const_mul a)
      simpa only [Function.comp_def,mul_one,mul_comm] using H
    have H := he.div_const a
    have h : (a*Complex.exp (a*z))/a = Complex.exp (a*z) := by field_simp [ha]
    rw [h] at H
    simpa only [primitive,term,pow_zero,one_mul] using H
  | succ n ih =>
    have H := ((term_hasDeriv n a z).sub (ih.const_mul ((n+1:ℕ):ℂ))).div_const a
    have h : (((n+1:ℕ):ℂ)*term n a z + a*term (n+1) a z - ((n+1:ℕ):ℂ)*term n a z)/a =
        term (n+1) a z := by field_simp [ha]; ring
    rw [h] at H
    convert H using 1 <;> rfl

private theorem primitive_zero {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    primitive a n 0 = (-1:ℂ)^n * (n.factorial:ℂ) / a^(n+1) := by
  induction n with
  | zero => simp [primitive]
  | succ n ih =>
    simp only [primitive,term,zero_pow (Nat.succ_ne_zero n),zero_mul,zero_sub,ih,
      Nat.factorial_succ,Nat.cast_mul,pow_succ]
    field_simp [ha]

private theorem term_norm {n : ℕ} (a : ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ‖term n a (t:ℂ)‖ = t^n * Real.exp (a.re*t) := by
  rw [term,norm_mul,norm_pow,Complex.norm_of_nonneg ht,Complex.norm_exp,Complex.mul_re]
  simp

private theorem term_measurable (n : ℕ) (a : ℂ) : Measurable (fun t : ℝ => term n a (t:ℂ)) := by
  unfold term
  fun_prop

private theorem integral_term_on {a : ℂ} (ha : a ≠ 0) (n : ℕ) (R : ℝ) :
    (∫ t in (0:ℝ)..R, term n a (t:ℂ)) = primitive a n (R:ℂ) - primitive a n 0 := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (primitive_hasDeriv ha n (t:ℂ)).comp_ofReal)
  apply Continuous.intervalIntegrable
  unfold term
  fun_prop

private theorem term_decay {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    Tendsto (fun t : ℝ => term n a (t:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.2
  have H := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n:ℝ) (-a.re) (by linarith)
  apply H.congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
  rw [term_norm a ht,Real.rpow_natCast,neg_neg]

private theorem primitive_decay {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    Tendsto (fun t : ℝ => primitive a n (t:ℂ)) atTop (𝓝 0) := by
  have h0 := term_decay ha 0
  induction n with
  | zero => simpa [term,primitive] using h0.div_const a
  | succ n ih =>
    have H := ((term_decay ha (n+1)).sub (ih.const_mul ((n+1:ℕ):ℂ))).div_const a
    simpa [primitive] using H

private theorem term_integrable {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    IntegrableOn (fun t : ℝ => term n a (t:ℂ)) (Ioi (0:ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=(n:ℝ)) (b:=(-a.re))
    (by have h : 0 ≤ (n:ℝ) := Nat.cast_nonneg _; linarith) (by norm_num) (by linarith)
  apply h.mono' (term_measurable n a).aestronglyMeasurable
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  rw [term_norm a (le_of_lt (show 0 < t from ht)),Real.rpow_natCast,Real.rpow_one,
    neg_neg]

private theorem integral_term_infinite {a : ℂ} (ha : a.re < 0) (n : ℕ) :
    (∫ t in Ioi (0:ℝ), term n a (t:ℂ)) = (-1:ℂ)^(n+1) * (n.factorial:ℂ) / a^(n+1) := by
  have ha₀ : a ≠ 0 := by intro h; rw [h,Complex.zero_re] at ha; exact lt_irrefl _ ha
  have H := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => (primitive_hasDeriv ha₀ n (t:ℂ)).comp_ofReal)
    (term_integrable ha n) (primitive_decay ha n)
  rw [Complex.ofReal_zero,primitive_zero ha₀,zero_sub] at H
  rw [H,pow_succ' (-1:ℂ)]
  ring


private noncomputable def moment (n : ℕ) (z : ℂ) : ℂ :=
  (-1:ℂ)^(n+1) * (n.factorial:ℂ) / z^(n+1)

private theorem moment_mul {z a : ℂ} (hz : z ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    z^n * moment n (z*a) = moment n a / z := by
  unfold moment
  rw [mul_pow,pow_succ z]
  field_simp [hz,ha]

private theorem moment_real_negative {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    moment n (-(ε:ℂ)) = (n.factorial:ℂ)/(ε:ℂ)^(n+1) := by
  unfold moment
  rw [← neg_one_mul (ε:ℂ),mul_pow]
  have he : (ε:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  field_simp [he]

private noncomputable def imagMoment (n : ℕ) (a ε : ℝ) : ℂ :=
  (Complex.I/2) * (Complex.I^n * moment n (Complex.I*(a:ℂ)-(ε:ℂ)) -
    (-Complex.I)^n * moment n (-Complex.I*(a:ℂ)-(ε:ℂ)))

private theorem dampedTerm (n : ℕ) (a ε t : ℝ) (i : ℂ) :
    (Real.exp (-ε*t):ℂ) * term n (a:ℂ) (i*(t:ℂ)) =
      i^n * term n (i*(a:ℂ)-(ε:ℂ)) (t:ℂ) := by
  simp only [term,Complex.ofReal_exp,Complex.ofReal_mul,Complex.ofReal_neg,mul_pow]
  have h : Complex.exp (-(ε:ℂ)*(t:ℂ)) * Complex.exp ((a:ℂ)*(i*(t:ℂ))) =
      Complex.exp ((i*(a:ℂ)-(ε:ℂ))*(t:ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [← h]
  ring

private theorem imag_eval {ε : ℝ} (hε : 0 < ε) (n : ℕ) (a : ℝ) :
    IntegrableOn (axisKernel (term n (a:ℂ)) ε) (Ioi (0:ℝ)) ∧
      axisAbel (term n (a:ℂ)) ε = imagMoment n a ε := by
  let p := Complex.I*(a:ℂ)-(ε:ℂ)
  let q := -Complex.I*(a:ℂ)-(ε:ℂ)
  have hp : p.re < 0 := by simp [p,Complex.mul_re,hε]
  have hq : q.re < 0 := by simp [q,Complex.mul_re,hε]
  have hu : IntegrableOn (fun t : ℝ => Complex.I^n * term n p (t:ℂ)) (Ioi (0:ℝ)) :=
    (term_integrable hp n).const_mul _
  have hv : IntegrableOn (fun t : ℝ => (-Complex.I)^n * term n q (t:ℂ)) (Ioi (0:ℝ)) :=
    (term_integrable hq n).const_mul _
  have he : axisKernel (term n (a:ℂ)) ε =
      fun t : ℝ => Complex.I^n * term n p (t:ℂ) - (-Complex.I)^n * term n q (t:ℂ) := by
    funext t
    unfold axisKernel
    rw [mul_sub,dampedTerm,dampedTerm]
  refine ⟨by rw [he]; exact hu.sub hv,?_⟩
  unfold axisAbel
  change (Complex.I/2) * (∫ t in Ioi (0:ℝ), axisKernel (term n (a:ℂ)) ε t) = _
  rw [he,integral_sub hu hv,integral_const_mul,integral_const_mul,
    integral_term_infinite hp,integral_term_infinite hq]
  rfl

private theorem imagMoment_at_zero {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    imagMoment n a 0 = moment n (a:ℂ) := by
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  unfold imagMoment
  simp only [Complex.ofReal_zero,sub_zero]
  rw [moment_mul Complex.I_ne_zero ha₀,moment_mul (neg_ne_zero.2 Complex.I_ne_zero) ha₀]
  field_simp [Complex.I_ne_zero]
  ring

private theorem imagMoment_zero_frequency {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    imagMoment n 0 ε = abelPart n 0 ε := by
  unfold imagMoment abelPart
  simp only [Complex.ofReal_zero,mul_zero,zero_sub,moment_real_negative hε]
  split_ifs with h
  · ring
  · exact (h trivial).elim

private theorem imagMoment_continuousAt {a : ℝ} (ha : a ≠ 0) (n : ℕ) :
    ContinuousAt (imagMoment n a) 0 := by
  have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
  have H (i : ℂ) (hi : i ≠ 0) : ContinuousAt (fun ε : ℝ => moment n (i*(a:ℂ)-(ε:ℂ))) 0 := by
    unfold moment
    have h : Continuous (fun ε : ℝ => (i*(a:ℂ)-(ε:ℂ))^(n+1)) :=
      (continuous_const.sub Complex.continuous_ofReal).pow _
    have hk : ContinuousAt (fun _ : ℝ => (-1:ℂ)^(n+1)*(n.factorial:ℂ)) 0 := continuousAt_const
    have hne : (i*(a:ℂ)-(0:ℝ))^(n+1) ≠ 0 := by
      simpa only [Complex.ofReal_zero,sub_zero] using pow_ne_zero (n+1) (mul_ne_zero hi ha₀)
    exact hk.div h.continuousAt hne
  unfold imagMoment
  exact ((H Complex.I Complex.I_ne_zero).const_mul (Complex.I^n) |>.sub
    ((H (-Complex.I) (neg_ne_zero.2 Complex.I_ne_zero)).const_mul ((-Complex.I)^n))).const_mul (Complex.I/2)

private theorem scalar_abel {n : ℕ} (a : ℝ) :
    Tendsto (fun ε => axisAbel (term n (a:ℂ)) ε - abelPart n a ε) (𝓝[>] 0) (𝓝 (regularValue n a)) := by
  by_cases ha : a = 0
  · subst a
    rw [show regularValue n 0 = 0 by simp [regularValue]]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
    have hε' : 0 < ε := hε
    rw [(imag_eval hε' n 0).2,imagMoment_zero_frequency hε',sub_self]
  · have E : imagMoment n a 0 = regularValue n a := by
      rw [imagMoment_at_zero ha,regularValue,if_neg ha]
      rfl
    have H : Tendsto (imagMoment n a) (𝓝[>] 0) (𝓝 (imagMoment n a 0)) :=
      (imagMoment_continuousAt ha n).tendsto.mono_left nhdsWithin_le_nhds
    rw [E] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:= Ioi (0:ℝ))] with ε hε
    have hε' : 0 < ε := hε
    rw [(imag_eval hε' n a).2,abelPart,if_neg ha,sub_zero]

private theorem real_pow_integral (n : ℕ) (r : ℝ) :
    (∫ t in (0:ℝ)..r, term n 0 (t:ℂ)) = (r:ℂ)^(n+1)/((n+1:ℕ):ℂ) := by
  simp only [term,zero_mul,Complex.exp_zero,mul_one,← Complex.ofReal_pow]
  rw [intervalIntegral.integral_ofReal,integral_pow]
  simp [Complex.ofReal_div,Complex.ofReal_pow,zero_pow (Nat.succ_ne_zero n)]

private theorem cutoff_real {n : ℕ} (a : ℝ) :
    Tendsto (fun R => (∫ t in (0:ℝ)..R, term n (a:ℂ) (t:ℂ)) - cutoffPart n a R) atTop (𝓝 (regularValue n a)) := by
  rcases lt_trichotomy a 0 with hneg | heq | hpos
  · have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hneg.ne
    have h : (a:ℂ).re < 0 := by simpa using hneg
    have E : -primitive (a:ℂ) n 0 = regularValue n a := by
      rw [primitive_zero ha₀,regularValue,if_neg hneg.ne,pow_succ' (-1:ℂ)]
      ring
    have H := (primitive_decay h n).sub (tendsto_const_nhds (x:=primitive (a:ℂ) n 0))
    rw [zero_sub,E] at H
    refine H.congr' (Eventually.of_forall fun R => ?_)
    dsimp only
    rw [integral_term_on ha₀,cutoffPart,if_neg (not_lt_of_ge hneg.le),if_neg hneg.ne,sub_zero]
  · subst a
    have he (R : ℝ) : (∫ t in (0:ℝ)..R, term n 0 (t:ℂ)) - cutoffPart n 0 R = 0 := by
      rw [real_pow_integral,cutoffPart,if_neg (lt_irrefl _),if_pos rfl,sub_self]
    simp only [Complex.ofReal_zero,he,regularValue]
    exact tendsto_const_nhds
  · have ha₀ : (a:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have he (R : ℝ) : (∫ t in (0:ℝ)..R, term n (a:ℂ) (t:ℂ)) - cutoffPart n a R = regularValue n a := by
      rw [integral_term_on ha₀,cutoffPart,if_pos hpos,primitive_zero ha₀,regularValue,if_neg hpos.ne',pow_succ' (-1:ℂ)]
      ring
    simp only [he]
    exact tendsto_const_nhds


private theorem weight_identity {u : ℝ} (hu : 0 < u) :
    1/(1-Real.exp (-u)) - 1/(Real.exp u-1) = 1 := by
  have hpos := Real.exp_pos u
  have hbig := Real.one_lt_exp_iff.mpr hu
  have h₁ : Real.exp u - 1 ≠ 0 := sub_ne_zero.mpr hbig.ne'
  have h₂ : 1 - (Real.exp u)⁻¹ ≠ 0 := sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ hbig).ne'
  rw [Real.exp_neg]
  field_simp [hpos.ne',h₁,h₂]

private theorem axis_linear {m : ℕ} (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ) (ε t : ℝ) :
    axisKernel (expPolynomial b d a) ε t = ∑ j, b j * axisKernel (term (d j) (a j:ℂ)) ε t := by
  simp only [axisKernel,expPolynomial,← Finset.sum_sub_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem axis_integrable {m : ℕ} (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ)
    {ε : ℝ} (hε : 0 < ε) : IntegrableOn (axisKernel (expPolynomial b d a) ε) (Ioi (0:ℝ)) ∧
      axisAbel (expPolynomial b d a) ε = ∑ j, b j * axisAbel (term (d j) (a j:ℂ)) ε := by
  have hI (j : Fin m) : IntegrableOn (fun t => b j * axisKernel (term (d j) (a j:ℂ)) ε t) (Ioi (0:ℝ)) :=
    ((imag_eval hε (d j) (a j)).1).const_mul _
  constructor
  · simp only [show axisKernel (expPolynomial b d a) ε = _ from funext (axis_linear b d a ε)]
    exact integrable_finsetSum _ (fun j _ => hI j)
  · simp only [axisAbel, axis_linear b d a ε]
    rw [integral_finsetSum _ (fun j _ => hI j),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [integral_const_mul]
    ring

private theorem real_linear {m : ℕ} (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ) (R : ℝ) :
    (∫ t in (0:ℝ)..R, expPolynomial b d a (t:ℂ)) =
      ∑ j, b j * (∫ t in (0:ℝ)..R, term (d j) (a j:ℂ) (t:ℂ)) := by
  have h (j : Fin m) : IntervalIntegrable (fun t : ℝ => b j * term (d j) (a j:ℂ) (t:ℂ)) volume 0 R := by
    apply Continuous.intervalIntegrable
    unfold term
    fun_prop
  unfold expPolynomial
  rw [intervalIntegral.integral_finsetSum (fun j _ => h j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [intervalIntegral.integral_const_mul]

private theorem regularization_equal {m : ℕ} (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ) :
    (∀ ε > 0, IntegrableOn (axisKernel (expPolynomial b d a) ε) (Ioi (0:ℝ))) ∧
    Tendsto (fun R => (∫ t in (0:ℝ)..R, expPolynomial b d a (t:ℂ)) -
      ∑ j, b j * cutoffPart (d j) (a j) R) atTop (𝓝 (∑ j, b j * regularValue (d j) (a j))) ∧
    Tendsto (fun ε => axisAbel (expPolynomial b d a) ε -
      ∑ j, b j * abelPart (d j) (a j) ε) (𝓝[>] 0) (𝓝 (∑ j, b j * regularValue (d j) (a j))) := by
  refine ⟨fun ε hε => (axis_integrable b d a hε).1, ?_, ?_⟩
  · have H := tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun j _ => (cutoff_real (n:=d j) (a j)).const_mul (b j))
    refine H.congr' (Eventually.of_forall fun R => ?_)
    dsimp only
    rw [real_linear, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _
  · have H := tendsto_finsetSum (Finset.univ : Finset (Fin m)) (fun j _ => (scalar_abel (n:=d j) (a j)).const_mul (b j))
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with ε hε
    rw [(axis_integrable b d a (show 0 < ε from hε)).2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => mul_sub _ _ _

private theorem convergent_cases {m : ℕ} (b : Fin m → ℂ) (d : Fin m → ℕ) (a : Fin m → ℝ)
    (ha : ∀ j, a j < 0) :
    IntegrableOn (fun t : ℝ => expPolynomial b d a (t:ℂ)) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), expPolynomial b d a (t:ℂ)) = ∑ j, b j * regularValue (d j) (a j) := by
  have hI (j : Fin m) : IntegrableOn (fun t : ℝ => b j * term (d j) (a j:ℂ) (t:ℂ)) (Ioi (0:ℝ)) :=
    (term_integrable (by simpa using ha j) (d j)).const_mul _
  unfold expPolynomial
  refine ⟨integrable_finsetSum _ (fun j _ => hI j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hI j)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [integral_const_mul, integral_term_infinite (show (a j:ℂ).re < 0 by simpa using ha j),
    regularValue, if_neg (ha j).ne]

private theorem first_degree_resonance {ε : ℝ} (hε : 0 < ε) :
    axisAbel (term 1 0) ε = -((ε:ℂ)^2)⁻¹ := by
  have H := (imag_eval hε 1 0).2
  rw [Complex.ofReal_zero,imagMoment_zero_frequency hε,abelPart,if_pos rfl] at H
  rw [H]
  have h : (Complex.I/2)*(Complex.I^1 - (-Complex.I)^1)*(Nat.factorial 1:ℂ) = -1 := by
    norm_num
    calc
      _ = Complex.I^2 := by ring
      _ = -1 := Complex.I_sq
  rw [h, div_eq_mul_inv, neg_one_mul]

private theorem growing_exp_abel :
    Tendsto (axisAbel (term 0 1)) (𝓝[>] 0) (𝓝 (-1)) := by
  have H := scalar_abel (n:=0) (1:ℝ)
  norm_num [abelPart,regularValue] at H
  exact H


theorem OMA.solution : type_of% @OMA.S_mo_369378.main := by
  refine ⟨fun _ h => weight_identity h, ?_, growing_exp_abel, fun _ h => first_degree_resonance h⟩
  intro m b d a
  obtain ⟨hI,hR,hA⟩ := regularization_equal b d a
  exact ⟨hI,hR,hA,convergent_cases b d a⟩
