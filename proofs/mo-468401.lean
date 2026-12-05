import OMAStatements.S_mo_468401

open OMA.S_mo_468401 Real MeasureTheory ProbabilityTheory

private theorem energy_formula (a t : ℝ) (ha : 0 < a) :
    energy a t = (exp (2*t) - exp (-2*a*t)) / (2*(1+a)) := by
  let c := -2*(1+a)
  have hc : c ≠ 0 := by dsimp [c]; nlinarith
  have he (s : ℝ) : (exp (t-s) * exp (-a*s))^2 = exp (2*t + c*s) := by
    rw [sq, ← exp_add, ← exp_add]
    congr 1
    dsimp [c]
    ring
  have hd (s : ℝ) : HasDerivAt (fun x : ℝ => exp (2*t+c*x)/c) (exp (2*t+c*s)) s := by
    have h : HasDerivAt (fun x : ℝ => 2*t+c*x) c s := by
      simpa using ((hasDerivAt_id s).const_mul c).const_add (2*t)
    simpa [hc] using h.exp.div_const c
  unfold energy
  simp_rw [he]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  simp only [mul_zero, add_zero]
  rw [show 2*t+c*t = -2*a*t by dsimp [c]; ring]
  rw [show c = -(2*(1+a)) by dsimp [c]; ring]
  rw [div_neg, div_neg]
  ring

private theorem mse_formula (a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    mse a t = (exp (2*t) - exp (-2*a*t)) / (2*(1+a)) := by
  have h : 0 ≤ energy a t :=
    intervalIntegral.integral_nonneg ht fun x _ => sq_nonneg _
  have v := @variance_fun_id_gaussianReal 0 (energy a t).toNNReal
  rw [variance_eq_integral measurable_id'.aemeasurable] at v
  rw [← energy_formula a t ha]
  simpa only [mse, errorLaw, integral_id_gaussianReal, sub_zero, id_eq, Real.coe_toNNReal _ h] using v

theorem OMA.solution : type_of% @OMA.S_mo_468401.main := by
  refine ⟨mse_formula, ?_, ?_⟩
  · intro a ha M hM
    let t := (M+1)*(1+a)
    have ht : 0 ≤ t := by dsimp [t]; positivity
    refine ⟨t, ht, ?_⟩
    rw [mse_formula a t ha ht, lt_div_iff₀ (by positivity)]
    have h1 := add_one_le_exp (2*t)
    have h2 : exp (-2*a*t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    dsimp [t] at *
    nlinarith
  · intro a ha
    rw [mse_formula a 1 ha zero_le_one]
    simp only [mul_one]
    have h := Real.exp_le_one_iff.mpr (show -2*a ≤ 0 by linarith)
    exact ⟨div_le_div_of_nonneg_right (by linarith) (by positivity),
      div_le_div_of_nonneg_right (sub_le_self _ (Real.exp_pos _).le) (by positivity)⟩
