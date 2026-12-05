import OMAStatements.S_mo_122593
import Mathlib

open MeasureTheory Complex

namespace OMA.P_mo_122593

/-- the counterexample: half uniform on [-1,1], half uniform on [-100,100] -/
noncomputable def g (t : ℝ) : ℝ :=
  (if |t| ≤ 1 then 1 / 4 else 0) + (if |t| ≤ 100 then 1 / 400 else 0)

lemma g_nonneg (t : ℝ) : 0 ≤ g t := by
  unfold g; split_ifs <;> norm_num

lemma g_even (t : ℝ) : g (-t) = g t := by
  simp [g, abs_neg]

lemma g_anti : AntitoneOn g (Set.Ici 0) := by
  intro s hs t ht hst
  have hs0 : (0 : ℝ) ≤ s := hs
  have ht0 : (0 : ℝ) ≤ t := ht
  simp only [g, abs_of_nonneg hs0, abs_of_nonneg ht0]
  split_ifs <;> linarith

lemma int_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : ℝ → E)
    (hc : Continuous h) :
    Integrable (fun t => g t • h t) ∧
    ∫ t, g t • h t = (1 / 4 : ℝ) • (∫ t in (-1 : ℝ)..1, h t)
      + (1 / 400 : ℝ) • ∫ t in (-100 : ℝ)..100, h t := by
  have e : (fun t => g t • h t) = fun t =>
      Set.indicator (Set.Icc (-1 : ℝ) 1) (fun t => (1 / 4 : ℝ) • h t) t
      + Set.indicator (Set.Icc (-100 : ℝ) 100) (fun t => (1 / 400 : ℝ) • h t) t := by
    funext t
    simp only [g, Set.indicator, Set.mem_Icc, abs_le]
    split_ifs <;> simp [add_smul]
  have i1 : Integrable (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun t => (1 / 4 : ℝ) • h t)) :=
    ((hc.const_smul _).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have i2 : Integrable (Set.indicator (Set.Icc (-100 : ℝ) 100) (fun t => (1 / 400 : ℝ) • h t)) :=
    ((hc.const_smul _).continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  refine ⟨by rw [e]; exact i1.add i2, ?_⟩
  rw [e, integral_add i1 i2, integral_indicator measurableSet_Icc,
    integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
    ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_smul,
    intervalIntegral.integral_smul]

lemma g_int : Integrable g ∧ ∫ t, g t = 1 := by
  have h := int_gen (fun _ => (1 : ℝ)) continuous_const
  simp only [smul_eq_mul, mul_one] at h
  refine ⟨h.1, ?_⟩
  rw [h.2]
  simp
  norm_num

/-- real part kernel -/
noncomputable def p (y t : ℝ) : ℝ := 1 / (1 + (y - t) ^ 2)
/-- imaginary part kernel -/
noncomputable def q (y t : ℝ) : ℝ := (y - t) / (1 + (y - t) ^ 2)

lemma den_pos (y t : ℝ) : 0 < 1 + (y - t) ^ 2 := by positivity

lemma p_cont (y : ℝ) : Continuous (p y) := by
  unfold p
  exact continuous_const.div (by fun_prop) (fun t => (den_pos y t).ne')

lemma q_cont (y : ℝ) : Continuous (q y) := by
  unfold q
  exact (by fun_prop : Continuous fun t : ℝ => y - t).div (by fun_prop)
    (fun t => (den_pos y t).ne')

lemma kern (y t : ℝ) :
    (1 + (y : ℂ) * I - (t : ℂ) * I)⁻¹ = ((p y t : ℝ) : ℂ) - I * ((q y t : ℝ) : ℂ) := by
  apply inv_eq_of_mul_eq_one_right
  have hd : ((1 : ℂ) + ((y : ℂ) - (t : ℂ)) ^ 2) ≠ 0 := by
    have := (den_pos y t).ne'
    exact_mod_cast this
  simp only [p, q]
  push_cast
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma P_eq (y a : ℝ) :
    ∫ t in (-a)..a, p y t = Real.arctan (y + a) - Real.arctan (y - a) := by
  have hd : ∀ t ∈ Set.uIcc (-a) a,
      HasDerivAt (fun t => -Real.arctan (y - t)) (p y t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => y - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub y
    have h2 := h1.arctan.neg
    refine h2.congr_deriv ?_
    unfold p
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((p_cont y).intervalIntegrable _ _)]
  ring_nf

lemma Q_eq (y a : ℝ) :
    ∫ t in (-a)..a, q y t
      = (1 / 2) * (Real.log (1 + (y + a) ^ 2) - Real.log (1 + (y - a) ^ 2)) := by
  have hd : ∀ t ∈ Set.uIcc (-a) a,
      HasDerivAt (fun t => -(1 / 2) * Real.log (1 + (y - t) ^ 2)) (q y t) t := by
    intro t _
    have h1 : HasDerivAt (fun t : ℝ => y - t) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub y
    have h2 := (((h1.pow 2).const_add 1).log (den_pos y t).ne').const_mul (-(1 / 2 : ℝ))
    refine h2.congr_deriv ?_
    simp only [Pi.pow_apply, Nat.cast_ofNat]
    unfold q
    have := (den_pos y t).ne'
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((q_cont y).intervalIntegrable _ _)]
  ring_nf

lemma cint (y a : ℝ) :
    ∫ t in (-a)..a, (1 + (y : ℂ) * I - (t : ℂ) * I)⁻¹
      = ((∫ t in (-a)..a, p y t : ℝ) : ℂ) - I * ((∫ t in (-a)..a, q y t : ℝ) : ℂ) := by
  simp only [kern]
  have c1 : Continuous fun t : ℝ => ((p y t : ℝ) : ℂ) := continuous_ofReal.comp (p_cont y)
  have c2 : Continuous fun t : ℝ => I * ((q y t : ℝ) : ℂ) :=
    continuous_const.mul (continuous_ofReal.comp (q_cont y))
  rw [intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]

/-- real part of the dispersion function at 1 + i y -/
noncomputable def AA (y : ℝ) : ℝ :=
  (1 / 4) * (∫ t in (-1 : ℝ)..1, p y t) + (1 / 400) * (∫ t in (-100 : ℝ)..100, p y t)
/-- minus the imaginary part of the dispersion function at 1 + i y -/
noncomputable def BB (y : ℝ) : ℝ :=
  (1 / 4) * (∫ t in (-1 : ℝ)..1, q y t) + (1 / 400) * (∫ t in (-100 : ℝ)..100, q y t)

lemma disp (y : ℝ) :
    OMA.S_mo_122593.dispersion g (1 + (y : ℂ) * I) = ((AA y : ℝ) : ℂ) - I * ((BB y : ℝ) : ℂ) := by
  have hc : Continuous fun t : ℝ => (1 + (y : ℂ) * I - (t : ℂ) * I)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) ?_
    intro t h0
    have := congrArg Complex.re h0
    simp at this
  have h := (int_gen _ hc).2
  unfold OMA.S_mo_122593.dispersion
  have e : (fun t : ℝ => (g t : ℂ) / (1 + (y : ℂ) * I - (t : ℂ) * I))
      = fun t : ℝ => g t • (1 + (y : ℂ) * I - (t : ℂ) * I)⁻¹ := by
    funext t
    rw [Complex.real_smul, div_eq_mul_inv]
  rw [e, h, cint, cint, Complex.real_smul, Complex.real_smul]
  simp only [AA, BB]
  push_cast
  ring

lemma inv_re_form (A B : ℝ) :
    ((((A : ℝ) : ℂ) - I * ((B : ℝ) : ℂ))⁻¹).re = A / (A * A + B * B) := by
  rw [Complex.inv_re]
  simp [Complex.normSq_apply]

lemma P1_bd : 0 ≤ (∫ t in (-1 : ℝ)..1, p 30 t) ∧ (∫ t in (-1 : ℝ)..1, p 30 t) ≤ 1 / 400 := by
  constructor
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro t _
    exact (div_pos one_pos (den_pos 30 t)).le
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (f := p 30) (C := 1 / 800) (by
        intro t ht
        rw [Set.uIoc_of_le (by norm_num)] at ht
        have h1 : (29 : ℝ) ≤ 30 - t := by linarith [ht.2]
        have h2 : (800 : ℝ) ≤ 1 + (30 - t) ^ 2 := by nlinarith
        have hp : 0 < p 30 t := by unfold p; exact div_pos one_pos (den_pos 30 t)
        rw [Real.norm_eq_abs, abs_of_pos hp]
        unfold p
        exact one_div_le_one_div_of_le (by norm_num) h2)
    have h3 := le_trans (le_abs_self _) (Real.norm_eq_abs _ ▸ h)
    norm_num at h3
    linarith

lemma arctan_ge {x : ℝ} (hx : 1 ≤ x) : Real.pi / 4 ≤ Real.arctan x := by
  rw [← Real.arctan_one]
  exact Real.arctan_strictMono.monotone hx

lemma log_bd {u v : ℝ} (hv : 0 < v) (huv : v ≤ u) :
    0 ≤ Real.log u - Real.log v ∧ Real.log u - Real.log v ≤ u / v - 1 := by
  have hu : 0 < u := lt_of_lt_of_le hv huv
  constructor
  · linarith [Real.log_le_log hv huv]
  · rw [← Real.log_div hu.ne' hv.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hu hv)

lemma final : ¬ ((OMA.S_mo_122593.dispersion g (1 + ((30 : ℝ) : ℂ) * I))⁻¹).re
    ≤ ((OMA.S_mo_122593.dispersion g 1)⁻¹).re := by
  have e1 : OMA.S_mo_122593.dispersion g 1
      = OMA.S_mo_122593.dispersion g (1 + ((0 : ℝ) : ℂ) * I) := by simp
  rw [e1, disp, disp, inv_re_form, inv_re_form]
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  -- bounds at y = 30
  obtain ⟨p1a, p1b⟩ := P1_bd
  have pw := P_eq 30 100
  have q1 := Q_eq 30 1
  have qw := Q_eq 30 100
  have a1 : Real.pi / 4 ≤ Real.arctan (30 + 100) := arctan_ge (by norm_num)
  have a2 : Real.arctan (30 + 100) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have a3 : Real.arctan (30 - 100) = -Real.arctan 70 := by
    rw [← Real.arctan_neg]; norm_num
  have a4 : Real.pi / 4 ≤ Real.arctan 70 := arctan_ge (by norm_num)
  have a5 : Real.arctan 70 < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  obtain ⟨l1a, l1b⟩ := log_bd (u := 1 + (30 + 1) ^ 2) (v := 1 + (30 - 1) ^ 2)
    (by norm_num) (by norm_num)
  obtain ⟨l2a, l2b⟩ := log_bd (u := 1 + (30 + 100) ^ 2) (v := 1 + (30 - 100) ^ 2)
    (by norm_num) (by norm_num)
  norm_num at q1 qw l1a l1b l2a l2b
  -- bounds at y = 0
  have p01 := P_eq 0 1
  have p0w := P_eq 0 100
  have q01 := Q_eq 0 1
  have q0w := Q_eq 0 100
  have b1 : Real.arctan (0 - 1) = -(Real.pi / 4) := by
    rw [← Real.arctan_one, ← Real.arctan_neg]; norm_num
  have b2 : Real.arctan (0 + 1) = Real.pi / 4 := by
    rw [← Real.arctan_one]; norm_num
  have b3 : Real.arctan (0 - 100) = -Real.arctan (0 + 100) := by
    rw [← Real.arctan_neg]; norm_num
  have b4 : Real.pi / 4 ≤ Real.arctan (0 + 100) := arctan_ge (by norm_num)
  have hB0 : BB 0 = 0 := by
    simp only [BB, q01, q0w]; norm_num
  have hC : 39 / 100 ≤ AA 0 := by
    simp only [AA, p01, p0w, b1, b2, b3]; linarith
  have hAlo : 39 / 10000 ≤ AA 30 := by
    simp only [AA, pw, a3]; linarith
  have hAhi : AA 30 ≤ 85 / 10000 := by
    simp only [AA, pw, a3]; linarith
  have hBlo : 0 ≤ BB 30 := by
    simp only [BB, q1, qw]; linarith
  have hBhi : BB 30 ≤ 211 / 10000 := by
    simp only [BB, q1, qw]; linarith
  rw [hB0]
  have hApos : 0 < AA 30 := by linarith
  have hCpos : 0 < AA 0 := by linarith
  have hBsq : BB 30 * BB 30 ≤ (211 / 10000) * (211 / 10000) :=
    mul_le_mul hBhi hBhi hBlo (by norm_num)
  have key : AA 30 * AA 30 + BB 30 * BB 30 < AA 30 * AA 0 := by nlinarith
  rw [not_le, mul_zero, add_zero, div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

end OMA.P_mo_122593

theorem OMA.solution : type_of% @OMA.S_mo_122593.main := by
  intro h
  exact OMA.P_mo_122593.final
    (h OMA.P_mo_122593.g OMA.P_mo_122593.g_nonneg OMA.P_mo_122593.g_int.1
      OMA.P_mo_122593.g_int.2 OMA.P_mo_122593.g_even OMA.P_mo_122593.g_anti 30)
