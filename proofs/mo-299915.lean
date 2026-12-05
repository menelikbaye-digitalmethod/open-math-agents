import OMAStatements.S_mo_299915

-- Problem: Hunting for holomorphic functions part 2: this time with non-local boundary condition
-- Upstream: formal-conjectures statements/mo-299915.lean:0 (declaration OMA.S_mo_299915.main)
-- Credit: @CoyStan (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.P299915
open S_mo_299915 Set MeasureTheory Complex
open scoped Topology

lemma step_lower (h x : ℝ) (b : ℝ → ℝ) :
    -(Real.log 2) / 2 ≤ boundaryStep h b x := by
  unfold boundaryStep
  dsimp only
  have H := Real.log_le_log (x := 1 / 2) (by norm_num)
    (y := (1 + Real.exp (2 * (-(x * Real.cos h) +
      (schwarzIntegral b (cexp (I * ↑h) * ↑x)).re))) / 2)
    (by have := Real.exp_pos (2 * (-(x * Real.cos h) +
      (schwarzIntegral b (cexp (I * ↑h) * ↑x)).re)); linarith)
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at H
  linarith

lemma iter_lower (h x : ℝ) (n : ℕ) :
    -(Real.log 2) / 2 ≤ (boundaryStep h)^[n] (fun _ => 0) x := by
  cases n with
  | zero => simp only [Function.iterate_zero, id_eq]; have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2); linarith
  | succ n => rw [Function.iterate_succ_apply']; apply step_lower

lemma data_bounds (h x : ℝ) :
    -(Real.log 2) / 2 ≤ boundaryData h x ∧ boundaryData h x ≤ 0 := by
  constructor
  · apply le_csInf (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact iter_lower h x n
  · apply csInf_le ⟨_, Set.forall_mem_range.mpr (iter_lower h x)⟩
    exact ⟨0, rfl⟩

lemma data_zero (h : ℝ) : boundaryData h 0 = 0 := by
  have H (n : ℕ) : (boundaryStep h)^[n] (fun _ => 0) 0 = 0 := by
    cases n with
    | zero => rfl
    | succ n => rw [Function.iterate_succ_apply']; norm_num [boundaryStep, schwarzIntegral]
  simp [boundaryData, H]

lemma schwarz_real (b : ℝ → ℝ) (x : ℝ) :
    schwarzIntegral b (x : ℂ) =
      ((2 * x / Real.pi * ∫ t : ℝ in Ioi 0, b t / (x ^ 2 + t ^ 2) : ℝ) : ℂ) := by
  unfold schwarzIntegral
  push_cast
  congr 1
  calc
    _ = ∫ t : ℝ in Ioi 0, ((b t / (x^2 + t^2) : ℝ) : ℂ) := by push_cast; rfl
    _ = _ := integral_ofReal


lemma real_formula (h x : ℝ) :
    exhibitedFunction h (x : ℂ) =
      (Real.exp (-x + 2 * x / Real.pi *
        ∫ t : ℝ in Ioi 0, boundaryData h t / (x^2 + t^2)) : ℝ) := by
  simp [exhibitedFunction, data_zero, schwarz_real, Complex.ofReal_exp]

lemma quad_real {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ puncturedQuadrant := by
  exact ⟨by exact_mod_cast hx.ne', by rw [arg_ofReal_of_nonneg hx.le],
    by rw [arg_ofReal_of_nonneg hx.le]; positivity⟩

lemma nonconstant (h : ℝ) :
    ∃ z ∈ puncturedQuadrant, ∃ w ∈ puncturedQuadrant,
      exhibitedFunction h z ≠ exhibitedFunction h w := by
  let a := (2 * (1:ℝ) / Real.pi) * ∫ t : ℝ in Ioi 0, boundaryData h t / (1^2 + t^2)
  let x := 2 + |a|
  have hx : 0 < x := by dsimp [x]; positivity
  refine ⟨(↑(1:ℝ) : ℂ), quad_real (by norm_num), ↑x, quad_real hx, ?_⟩
  rw [real_formula, real_formula]
  apply Ne.symm
  apply mt Complex.ofReal_inj.mp
  apply ne_of_lt
  apply Real.exp_lt_exp.mpr
  have hi : (∫ t : ℝ in Ioi 0, boundaryData h t / (x^2 + t^2)) ≤ 0 :=
    integral_nonpos fun t => div_nonpos_of_nonpos_of_nonneg (data_bounds h t).2 (by positivity)
  have H := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ 2*x/Real.pi by positivity) hi
  change -x + _ < -1 + a
  dsimp only [x]
  linarith [neg_abs_le a]

lemma schwarz_meas {b : ℝ → ℝ} (hb : Measurable b) : Measurable (schwarzIntegral b) := by
  let F (p : ℂ × ℝ) : ℂ := ↑(b p.2) / (p.1^2 + (p.2 : ℂ)^2)
  have hF : Measurable F := by dsimp [F]; fun_prop
  have H := hF.stronglyMeasurable.integral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
  exact (by fun_prop : Measurable (fun z : ℂ => 2 * z / (Real.pi : ℂ))).mul H.measurable

lemma step_meas (h : ℝ) {b : ℝ → ℝ} (hb : Measurable b) : Measurable (boundaryStep h b) := by
  have hF := schwarz_meas hb
  unfold boundaryStep
  generalize schwarzIntegral b = F at *
  fun_prop

lemma iter_meas (h : ℝ) (n : ℕ) : Measurable ((boundaryStep h)^[n] (fun _ => 0)) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => rw [Function.iterate_succ_apply']; exact step_meas h ih

lemma data_meas (h : ℝ) : Measurable (boundaryData h) :=
  Measurable.iInf (iter_meas h)

private lemma den_factor (z : ℂ) (t : ℝ) :
    z^2 + (t : ℂ)^2 = (z + t * I) * (z - t * I) := by
  linear_combination (↑t : ℂ)^2 * Complex.I_sq

lemma den_lower {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    z.re^2 ≤ ‖z^2 + (t : ℂ)^2‖ := by
  rw [den_factor, norm_mul, sq]
  apply mul_le_mul _ _ hz.le (norm_nonneg _)
  · simpa using re_le_norm (z + t * I)
  · simpa using re_le_norm (z - t * I)

lemma den_ne {z : ℂ} (hz : 0 < z.re) (t : ℝ) : z^2 + (t : ℂ)^2 ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (sq_pos_of_pos hz) (den_lower hz t))

noncomputable def denBound (z : ℂ) : ℝ := 1 + (1 + ‖z‖^2) / z.re^2

lemma inv_den_bound {z : ℂ} (hz : 0 < z.re) (t : ℝ) :
    ‖(z^2 + (t : ℂ)^2)⁻¹‖ ≤ denBound z * (1 + t^2)⁻¹ := by
  let D := ‖z^2 + (t : ℂ)^2‖
  have hD : 0 < D := norm_pos_iff.mpr (den_ne hz t)
  have ht : t^2 ≤ D + ‖z‖^2 := by
    have H := norm_sub_le (z^2 + (t:ℂ)^2) (z^2)
    simpa [D, norm_pow, sq_abs] using H
  have hc : 0 ≤ (1 + ‖z‖^2) / z.re^2 := by positivity
  have H := mul_le_mul_of_nonneg_left (den_lower hz t) hc
  rw [div_mul_cancel₀ _ (pow_ne_zero 2 hz.ne')] at H
  rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  change D⁻¹ * _ ≤ _
  rw [← div_eq_inv_mul, div_le_iff₀ hD]
  dsimp only [denBound]
  change _ ≤ (1 + _) * D
  change _ ≤ _ * D at H
  linarith

lemma den_integrable {z : ℂ} (hz : 0 < z.re) {b : ℝ → ℝ} (hb : Measurable b)
    {C : ℝ} (hC : ∀ t ∈ Ioi 0, |b t| ≤ C) :
    IntegrableOn (fun t : ℝ => (b t : ℂ) / (z^2 + (t : ℂ)^2)) (Ioi 0) := by
  apply ((integrable_inv_one_add_sq.const_mul (C * denBound z)).integrableOn).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul (hC t ht) (inv_den_bound hz t) (norm_nonneg _) ((abs_nonneg _).trans (hC t ht))

lemma schwarz_axis_re (b : ℝ → ℝ) (x : ℝ) : (schwarzIntegral b (I * x)).re = 0 := by
  have H : (∫ t : ℝ in Ioi 0, (b t : ℂ) / ((I * x)^2 + (t : ℂ)^2)) =
      ((∫ t : ℝ in Ioi 0, b t / (-x^2 + t^2) : ℝ) : ℂ) := by
    calc
      _ = ∫ t : ℝ in Ioi 0, ((b t / (-x^2 + t^2) : ℝ) : ℂ) := by simp [mul_pow, Complex.I_sq]
      _ = _ := integral_ofReal
  simp [schwarzIntegral, H, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im]

lemma norm_axis (h x : ℝ) : ‖exhibitedFunction h (I * x)‖ = Real.exp (boundaryData h x) := by
  simp [exhibitedFunction, norm_exp, schwarz_axis_re]

noncomputable def kernel (z : ℂ) (t : ℝ) : ℂ :=
  (2*z / (Real.pi : ℂ)) / (z^2 + (t : ℂ)^2)

lemma weighted_int {z : ℂ} (hz : 0 < z.re) {b : ℝ → ℝ} (hb : Measurable b)
    {C : ℝ} (hC : ∀ t ∈ Ioi 0, |b t| ≤ C) :
    IntegrableOn (fun t => kernel z t * ↑(b t)) (Ioi 0) := by
  have E (t : ℝ) : kernel z t * ↑(b t) = 2*z / (Real.pi : ℂ) * (↑(b t) / (z^2 + (t : ℂ)^2)) := by unfold kernel; ring
  simp_rw [E]
  exact (den_integrable hz hb hC).const_mul _

lemma schwarz_eq (b : ℝ → ℝ) (z : ℂ) :
    schwarzIntegral b z = ∫ t : ℝ in Ioi 0, kernel z t * ↑(b t) := by
  rw [schwarzIntegral, ← integral_const_mul]
  congr 1; ext t; unfold kernel; ring

lemma kernel_split {z : ℂ} (hz : 0 < z.re) (t : ℝ) : kernel z t = ((z + t * I)⁻¹ + (z - t * I)⁻¹) / (Real.pi : ℂ) := by
  have hp : z + t * I ≠ 0 := by
    intro H
    simpa [hz.ne'] using congrArg re H
  have hm : z - t * I ≠ 0 := by
    intro H
    simpa [hz.ne'] using congrArg re H
  unfold kernel
  rw [den_factor]
  field_simp
  ring

lemma kernel_re_nonneg {z : ℂ} (hz : 0 < z.re) (t : ℝ) : 0 ≤ (kernel z t).re := by
  rw [kernel_split hz, Complex.div_ofReal_re, add_re, inv_re, inv_re]
  simp only [add_re, sub_re, mul_I_re, ofReal_im, neg_zero, add_zero, sub_zero]
  exact div_nonneg (add_nonneg (div_nonneg hz.le (normSq_nonneg _))
    (div_nonneg hz.le (normSq_nonneg _))) Real.pi_pos.le

lemma schwarz_mono {z : ℂ} (hz : 0 < z.re) {a b : ℝ → ℝ} {C : ℝ}
    (ha : Measurable a) (hb : Measurable b)
    (hA : ∀ t ∈ Ioi 0, |a t| ≤ C) (hB : ∀ t ∈ Ioi 0, |b t| ≤ C)
    (hab : ∀ t ∈ Ioi 0, a t ≤ b t) :
    (schwarzIntegral a z).re ≤ (schwarzIntegral b z).re := by
  rw [schwarz_eq, schwarz_eq]
  have A := weighted_int hz ha hA
  have B := weighted_int hz hb hB
  change @RCLike.re ℂ _ _ ≤ @RCLike.re ℂ _ _
  rw [← integral_re A, ← integral_re B]
  apply integral_mono_ae A.re B.re
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
  change (_ * (a t : ℂ)).re ≤ (_ * (b t : ℂ)).re
  simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  exact mul_le_mul_of_nonneg_left (hab t ht) (kernel_re_nonneg hz t)

lemma ray_re (h x : ℝ) : (cexp (I * ↑h) * ↑x).re = Real.cos h * x := by
  simp [mul_re, mul_im, Complex.exp_re]

lemma iter_step_down (h : ℝ) (hc : 0 < Real.cos h) (n : ℕ) :
    ∀ x ∈ Ioi (0 : ℝ),
      (boundaryStep h)^[n+1] (fun _ => 0) x ≤ (boundaryStep h)^[n] (fun _ => 0) x ∧
      (boundaryStep h)^[n] (fun _ => 0) x ≤ 0 := by
  induction n with
  | zero =>
    intro x hx
    change boundaryStep h (fun _ => 0) x ≤ 0 ∧ (0 : ℝ) ≤ 0
    refine ⟨?_, le_rfl⟩
    simp [boundaryStep, schwarzIntegral]
    apply div_nonpos_of_nonpos_of_nonneg _ (by norm_num)
    apply Real.log_nonpos (by positivity)
    have H := Real.exp_le_one_iff.mpr (by nlinarith [mul_pos (show 0 < x from hx) hc] : -(2 * (x * Real.cos h)) ≤ 0)
    linarith
  | succ n ih =>
    let f := fun k : ℕ => (boundaryStep h)^[k] (fun _ => 0)
    have bound (k : ℕ) {t : ℝ} (ht : f k t ≤ 0) : |f k t| ≤ Real.log 2 / 2 := by
      rw [abs_of_nonpos ht]; have := iter_lower h t k; dsimp [f]; linarith
    intro x hx
    refine ⟨?_, (ih x hx).1.trans (ih x hx).2⟩
    conv_lhs => rw [Function.iterate_succ_apply']
    conv_rhs => rw [Function.iterate_succ_apply']
    change boundaryStep h (f (n+1)) x ≤ boundaryStep h (f n) x
    have H := schwarz_mono (z := cexp (I * ↑h) * ↑x)
      (by rw [ray_re]; exact mul_pos hc hx)
      (iter_meas h (n+1)) (iter_meas h n)
      (fun t ht => bound (n+1) ((ih t ht).1.trans (ih t ht).2))
      (fun t ht => bound n (ih t ht).2) (fun t ht => (ih t ht).1)
    dsimp only [boundaryStep]
    gcongr

open Filter

lemma data_fixed (h : ℝ) (hc : 0 < Real.cos h) (x : ℝ) (hx : 0 < x) :
    boundaryData h x = boundaryStep h (boundaryData h) x := by
  let f := fun k : ℕ => (boundaryStep h)^[k] (fun _ => 0)
  let z := cexp (I * ↑h) * ↑x
  have hz : 0 < z.re := by dsimp [z]; rw [ray_re]; exact mul_pos hc hx
  have lim (t : ℝ) (ht : 0 < t) : Tendsto (fun n => f n t) atTop (𝓝 (boundaryData h t)) :=
    tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => (iter_step_down h hc n t ht).1)
      ⟨_, Set.forall_mem_range.mpr (iter_lower h t)⟩
  let C := Real.log 2 / 2
  have hC (n : ℕ) {t : ℝ} (ht : 0 < t) : |f n t| ≤ C := by
    rw [abs_of_nonpos (iter_step_down h hc n t ht).2]
    have := iter_lower h t n
    dsimp [C, f]; linarith
  have H := tendsto_integral_of_dominated_convergence (μ := volume.restrict (Ioi (0:ℝ)))
    (F := fun n t => (f n t : ℂ) / (z^2 + (t : ℂ)^2))
    (f := fun t => (boundaryData h t : ℂ) / (z^2 + (t : ℂ)^2))
    (fun t => (C * denBound z) * (1 + t^2)⁻¹)
    (fun n => (den_integrable hz (iter_meas h n) (fun _ ht => hC n ht)).aestronglyMeasurable)
    ((integrable_inv_one_add_sq.const_mul _).integrableOn)
    (by
      intro n
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      rw [div_eq_mul_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (hC n ht) (inv_den_bound hz t) (norm_nonneg _) ((abs_nonneg _).trans (hC n ht)))
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
      exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (lim t ht)).div_const _)
  have S : Tendsto (fun n => schwarzIntegral (f n) z) atTop (𝓝 (schwarzIntegral (boundaryData h) z)) :=
    tendsto_const_nhds.mul H
  have L : Tendsto (fun n => boundaryStep h (f n) x) atTop (𝓝 (boundaryStep h (boundaryData h) x)) := by
    have Hre := Complex.continuous_re.continuousAt.tendsto.comp S
    unfold boundaryStep
    change Tendsto (fun n => Real.log ((1 + Real.exp (2 * (-(x * Real.cos h) + (schwarzIntegral (f n) z).re))) / 2) / 2) _ _
    apply Filter.Tendsto.div_const
    apply (Real.continuousAt_log (by positivity)).tendsto.comp
    exact (tendsto_const_nhds.add (Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_const_nhds.add Hre)))).div_const _
  apply tendsto_nhds_unique _ L
  simpa only [Function.comp_def, f, Function.iterate_succ_apply'] using
    (lim x hx).comp (tendsto_add_atTop_nat 1)

lemma schwarz_diff {b : ℝ → ℝ} (hb : Measurable b) {C : ℝ}
    (hC : ∀ t ∈ Ioi 0, |b t| ≤ C) {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ (schwarzIntegral b) z := by
  let r := z.re / 2
  let R := ‖z‖ + 1
  let s := {w : ℂ | r < w.re ∧ ‖w‖ < R}
  have hr : 0 < r := by dsimp [r]; positivity
  have hs : s ∈ 𝓝 z := ((isOpen_lt continuous_const continuous_re).inter
    (isOpen_lt continuous_norm continuous_const)).mem_nhds
      (show r < z.re ∧ ‖z‖ < R by dsimp [r, R]; constructor <;> linarith)
  let F (w : ℂ) (t : ℝ) := (b t : ℂ) / (w^2 + (t : ℂ)^2)
  let G (w : ℂ) (t : ℝ) := (b t : ℂ) * (-(2*w)) * (w^2 + (t : ℂ)^2)⁻¹ * (w^2 + (t : ℂ)^2)⁻¹
  let M := 1 + (1+R^2) / r^2
  let K := C * (2*R) * (r^2)⁻¹ * M
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (0 : ℝ))) (F := F) (F' := G)
    (bound := fun t => K * (1+t^2)⁻¹) hs
    (Eventually.of_forall fun _ => Measurable.aestronglyMeasurable (by dsimp [F]; fun_prop))
    (den_integrable hz hb hC) (Measurable.aestronglyMeasurable (by dsimp [G]; fun_prop))
    (by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht w hw
      obtain ⟨hl,hu⟩ := hw
      have hw' : 0 < w.re := hr.trans hl
      have hsq : r^2 ≤ w.re^2 := by gcongr
      have hD : r^2 ≤ ‖w^2 + (t : ℂ)^2‖ := hsq.trans (den_lower hw' t)
      have hM : denBound w ≤ M := by dsimp [denBound, M]; gcongr
      have h1 : ‖(w^2 + (t : ℂ)^2)⁻¹‖ ≤ (r^2)⁻¹ := by rw [norm_inv]; gcongr
      have h2 := (inv_den_bound hw' t).trans
        (mul_le_mul_of_nonneg_right hM (by positivity))
      dsimp only [G, K]
      rw [mul_assoc (C * _ * _) M]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_ofNat]
      have hb0 := hC t ht
      have hc0 := (abs_nonneg _).trans hb0
      have hr0 := (norm_nonneg w).trans hu.le
      gcongr)
    ((integrable_inv_one_add_sq.const_mul K).integrableOn)
    (by
      apply Eventually.of_forall
      intro t w hw
      have H := (((hasDerivAt_id w).fun_pow 2).add_const ((t : ℂ)^2)).inv
        (den_ne (hr.trans hw.1) t)
      simpa [F, G, div_eq_mul_inv, mul_assoc, pow_two] using H.const_mul (b t : ℂ))
  apply DifferentiableAt.mul _ hI.2.differentiableAt
  fun_prop

lemma mass_real {x : ℝ} (hx : 0 < x) : schwarzIntegral (fun _ => 1) (x : ℂ) = 1 := by
  rw [schwarz_real]
  have H := integral_comp_mul_left_Ioi' (fun t : ℝ => 1 / (x^2 + t^2)) 0 hx
  have E (t : ℝ) : 1 / (x^2 + (x*t)^2) = (x^2)⁻¹ * (1+t^2)⁻¹ := by
    rw [show x^2 + (x*t)^2 = x^2*(1+t^2) by ring, one_div, mul_inv_rev]; ring
  simp only [mul_zero, smul_eq_mul, E, integral_const_mul, integral_Ioi_inv_one_add_sq,
    Real.arctan_zero, sub_zero] at H
  rw [← H]
  norm_cast
  field_simp

lemma mass {z : ℂ} (hz : 0 < z.re) : schwarzIntegral (fun _ => 1) z = 1 := by
  let U := {w : ℂ | 0 < w.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : DifferentiableOn ℂ (schwarzIntegral (fun _ => 1)) U :=
    fun w hw => (schwarz_diff measurable_const (C := 1) (by simp) hw).differentiableWithinAt
  apply hd.analyticOnNhd ho |>.eqOn_of_preconnected_of_frequently_eq
    (g := fun _ => 1) analyticOnNhd_const (convex_halfSpace_re_gt 0).isPreconnected
    (z₀ := 1) (by norm_num [U]) _ hz
  rw [frequently_nhdsWithin_iff, Metric.nhds_basis_ball.frequently_iff]
  intro ε hε
  refine ⟨((1 + ε/2 : ℝ) : ℂ), ?_, mass_real (by positivity), ?_⟩
  · change dist _ _ < _
    rw [dist_eq_norm]; push_cast; simp [abs_of_pos hε]; linarith
  · change ((1 + ε/2 : ℝ) : ℂ) ≠ 1
    norm_cast
    linarith

lemma interior_formula (h : ℝ) {z : ℂ} (hz : 0 < z.re) :
    exhibitedFunction h z = cexp (-z + schwarzIntegral (boundaryData h) z) := by
  let c := boundaryData h z.im
  have A := weighted_int hz (data_meas h) (C := Real.log 2 / 2) (fun t _ => by
    rw [abs_of_nonpos (data_bounds h t).2]; linarith [(data_bounds h t).1])
  have B := weighted_int hz (b := fun _ => 1) measurable_const (C := 1) (by simp)
  have hc : IntegrableOn (fun t => kernel z t * (c : ℂ)) (Ioi 0) := by
    simpa [IntegrableOn] using B.mul_const (c : ℂ)
  have m := mass hz
  rw [schwarz_eq] at m
  simp only [ofReal_one, mul_one] at m
  unfold exhibitedFunction
  dsimp only
  apply congrArg cexp
  change -z + ↑c + schwarzIntegral (fun t => boundaryData h t - c) z = _
  rw [schwarz_eq, schwarz_eq]
  simp_rw [ofReal_sub, mul_sub]
  rw [integral_sub A hc, integral_mul_const, m]
  ring

lemma schwarz_analytic {b : ℝ → ℝ} (hb : Measurable b) {C : ℝ}
    (hC : ∀ t ∈ Ioi 0, |b t| ≤ C) {z : ℂ} (hz : 0 < z.re) :
    AnalyticAt ℂ (schwarzIntegral b) z := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  exact schwarz_diff hb hC hw

lemma data_abs (h t : ℝ) : |boundaryData h t| ≤ Real.log 2 / 2 := by
  rw [abs_of_nonpos (data_bounds h t).2]; linarith [(data_bounds h t).1]

noncomputable def rayQ (h : ℝ) (w : ℂ) : ℂ :=
  -(w * (Real.cos h : ℂ)) + schwarzIntegral (boundaryData h) (cexp (I * ↑h) * w)

lemma rayQ_analytic {h : ℝ} {w : ℂ} (hw : 0 < (cexp (I * ↑h) * w).re) :
    AnalyticAt ℂ (rayQ h) w := by
  have H := schwarz_analytic (data_meas h) (fun t _ => data_abs h t) hw
  exact ((analyticAt_id.mul analyticAt_const).neg).add
    (H.comp ((analyticAt_const (v := cexp (I * ↑h))).mul analyticAt_id))

noncomputable def rayP (h : ℝ) (w : ℂ) : ℂ :=
  (1 + cexp (rayQ h w + (starRingEnd ℂ) (rayQ h ((starRingEnd ℂ) w)))) / 2

lemma rayP_real (h x : ℝ) : rayP h (x : ℂ) = (( (1 + Real.exp (2 * (rayQ h x).re)) / 2 : ℝ) : ℂ) := by
  simp [rayP, Complex.add_conj, ofReal_exp]

noncomputable def dataExt (h : ℝ) (w : ℂ) : ℂ := Complex.log (rayP h w) / 2

lemma dataExt_real {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    dataExt h (x : ℂ) = (boundaryData h x : ℂ) := by
  rw [data_fixed h hc x hx]
  simp only [dataExt, rayP_real, ← ofReal_log (by positivity : 0 ≤ (1 + Real.exp (2 * (rayQ h x).re)) / 2)]
  simp [boundaryStep, rayQ, mul_re, -Complex.ofReal_cos]

lemma dataExt_analytic {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (dataExt h) (x : ℂ) := by
  have H : 0 < (cexp (I * ↑h) * ↑x).re := by rw [ray_re]; positivity
  have Hq := rayQ_analytic H
  have Hc : AnalyticAt ℂ ((starRingEnd ℂ) ∘ rayQ h ∘ (starRingEnd ℂ)) (x : ℂ) := by
    apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
    have Hn := (Complex.analyticAt_iff_eventually_differentiableAt.mp Hq)
    have Ht : Tendsto (starRingEnd ℂ) (𝓝 (x : ℂ)) (𝓝 (x : ℂ)) := by
      simpa using Complex.continuous_conj.continuousAt (x := (x : ℂ)) |>.tendsto
    filter_upwards [Ht.eventually Hn] with w hw
    simpa using hw.conj_conj
  have Hp : AnalyticAt ℂ (rayP h) (x : ℂ) :=
    (analyticAt_const.add ((Hq.add Hc).cexp)).div_const
  exact (Hp.clog (by rw [rayP_real, ofReal_mem_slitPlane]; positivity)).div_const

noncomputable def extended (h : ℝ) (z : ℂ) : ℂ :=
  let v := dataExt h (-I*z)
  cexp (-z + v + ∫ t : ℝ in Ioi 0, kernel z t * ((boundaryData h t : ℂ) - v))

lemma extended_interior (h : ℝ) {z : ℂ} (hz : 0 < z.re) :
    extended h z = cexp (-z + schwarzIntegral (boundaryData h) z) := by
  let v := dataExt h (-I*z)
  have A := weighted_int hz (data_meas h) (fun t _ => data_abs h t)
  have B := weighted_int hz (b := fun _ => 1) measurable_const (C := 1) (by simp)
  have V : IntegrableOn (fun t => kernel z t * v) (Ioi 0) := by
    simpa [IntegrableOn] using B.mul_const v
  have m := mass hz
  rw [schwarz_eq] at m
  simp only [ofReal_one, mul_one] at m
  unfold extended
  dsimp only
  apply congrArg cexp
  change -z + v + _ = _
  simp_rw [mul_sub]
  rw [integral_sub A V, integral_mul_const, m, schwarz_eq]
  ring

lemma extended_axis {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    extended h (I*x) = exhibitedFunction h (I*x) := by
  have E : -I * (I * x) = (x : ℂ) := by rw [← mul_assoc]; simp
  simp [extended, exhibitedFunction, E, dataExt_real hc hx, schwarz_eq, mul_im]

lemma analytic_integral_ball {F : ℂ → ℝ → ℂ} {B : ℝ → ℝ} {μ : Measure ℝ}
    {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hm : ∀ w, AEStronglyMeasurable (F w) μ) (hB : Integrable B μ)
    (hF : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball c r,
      DifferentiableAt ℂ (fun u => F u t) w ∧ ‖F w t‖ ≤ B t) :
    AnalyticAt ℂ (fun w => ∫ t, F w t ∂μ) c := by
  let s := Metric.ball c (r/2)
  have hs : s ⊆ Metric.ball c r := Metric.ball_subset_ball (by linarith)
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [Metric.ball_mem_nhds c (half_pos hr)] with y hy
  let D := fun (w : ℂ) (t : ℝ) => deriv (fun u => F u t) w
  have hmD : AEStronglyMeasurable (D y) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] y)
      (f := fun u t => slope (fun v => F v t) y u)
    · intro u; simp only [slope_def_field, div_eq_mul_inv]; exact ((hm u).sub (hm y)).mul_const _
    · filter_upwards [hF] with t ht
      exact (ht y (hs hy)).1.hasDerivAt.tendsto_slope
  have H := hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun t => (2 / (r/2)) * B t) (Metric.isOpen_ball.mem_nhds hy)
    (Eventually.of_forall hm)
    (hB.mono' (hm y) (hF.mono fun t ht => (ht y (hs hy)).2)) hmD
    (by
      filter_upwards [hF] with t ht w hw
      have sub : Metric.ball w (r/2) ⊆ Metric.ball c r :=
        Metric.ball_subset_ball' (by have := Metric.mem_ball.mp hw; linarith)
      have hd : DifferentiableOn ℂ (fun u => F u t) (Metric.ball w (r/2)) :=
        fun u hu => (ht u (sub hu)).1.differentiableWithinAt
      have maps : MapsTo (fun u => F u t) (Metric.ball w (r/2))
          (Metric.closedBall (F w t) (2 * B t)) := by
        intro u hu
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [(ht u (sub hu)).2, (ht w (hs hw)).2])
      exact (Complex.norm_deriv_le_div_of_mapsTo_ball hd maps (half_pos hr)).trans_eq (by ring))
    (hB.const_mul _) (hF.mono fun t ht w hw => (ht w (hs hw)).1.hasDerivAt)
  exact H.2.differentiableAt

noncomputable def regF (B : ℂ → ℂ) (w : ℂ) (t : ℝ) := dslope B (t : ℂ) w / ((t : ℂ) + w)

lemma regF_eq {B : ℂ → ℂ} {w : ℂ} {t : ℝ} (hne : w ≠ (t : ℂ)) :
    regF B w t = (B t - B w) / ((t : ℂ)^2 - w^2) := by
  rw [regF, dslope_of_ne _ hne, slope_def_field, div_div]
  rw [show (w - (t : ℂ)) * (↑t + w) = -((t : ℂ)^2 - w^2) by ring]
  rw [div_neg, ← neg_div, neg_sub]

lemma ae_coe_ne (w : ℂ) : ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), w ≠ (t : ℂ) := by
  apply ae_restrict_of_ae
  have H : ∀ᵐ t : ℝ, t ∉ ({w.re} : Set ℝ) := by rw [ae_iff]; simp
  filter_upwards [H] with t ht h
  exact ht (by simpa using (congrArg re h).symm)

lemma regF_ae {b : ℝ → ℝ} {B : ℂ → ℂ} (hb : ∀ t : ℝ, 0 < t → B t = (b t : ℂ)) (w : ℂ) :
    regF B w =ᵐ[volume.restrict (Ioi 0)] fun t : ℝ => (↑(b t) - B w) / ((t : ℂ)^2 - w^2) := by
  filter_upwards [ae_coe_ne w, ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t hn ht
  rw [regF_eq hn, hb t ht]

lemma reg_integral_analytic {b : ℝ → ℝ} (hb : Measurable b) {C : ℝ}
    (hC : ∀ t > 0, |b t| ≤ C) {B : ℂ → ℂ}
    (hmatch : ∀ t : ℝ, 0 < t → B t = (b t : ℂ))
    {x : ℝ} (hx : 0 < x) (hB : AnalyticAt ℂ B (x : ℂ)) :
    AnalyticAt ℂ (fun w => ∫ t : ℝ in Ioi 0, regF B w t) (x : ℂ) := by
  let c : ℂ := ↑x
  let L := ‖B c‖ + 1
  have hc : 0 ≤ C := (abs_nonneg _).trans (hC x hx)
  have hL : 0 < L := by dsimp [L]; positivity
  have hev : ∀ᶠ w in 𝓝 c, AnalyticAt ℂ B w ∧ ‖B w‖ < L ∧ x/2 < w.re := by
    exact hB.eventually_analyticAt.and ((hB.continuousAt.norm.eventually_lt_const
      (show ‖B c‖ < L by dsimp [L]; linarith)).and
      (continuous_re.continuousAt.eventually_const_lt (show x/2 < c.re by dsimp [c]; simp; linarith)))
  obtain ⟨ε, hε, good⟩ := Metric.eventually_nhds_iff.mp hev
  let r := ε/8
  let R := ‖c‖ + r
  let d := r*(x/2)
  let N := (2*L / (4*r)) / (x/2)
  let J := N * (1+(x+2*r)^2)
  let K := (C+L)*(1+(1+R^2)/d)
  have hr : 0 < r := by dsimp [r]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hin {w : ℂ} (hw : w ∈ Metric.ball c r) : dist w c < ε :=
    (Metric.mem_ball.mp hw).trans (by dsimp [r]; linarith)
  apply analytic_integral_ball (r := r) (B := fun t => (J+K)*(1+t^2)⁻¹) hr
    (fun w => (Measurable.aestronglyMeasurable (by fun_prop :
      Measurable (fun t : ℝ => (↑(b t) - B w) / ((t : ℂ)^2 - w^2)))).congr (regF_ae hmatch w).symm)
    ((integrable_inv_one_add_sq.const_mul _).integrableOn)
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht w hw
  change 0 < t at ht
  have hwg := good (hin hw)
  have hnum : x/2 ≤ ‖(t : ℂ) + w‖ :=
    le_trans (by simp; linarith [hwg.2.2]) (re_le_norm (↑t+w))
  have hpos : 0 < ‖(t : ℂ) + w‖ := (half_pos hx).trans_le hnum
  have an : AnalyticOnNhd ℂ B (Metric.ball c ε) := fun u hu => (good hu).1
  have hds : DifferentiableAt ℂ (dslope B (t : ℂ)) w := by
    by_cases he : w = (t : ℂ)
    · have hnh := Metric.isOpen_ball.mem_nhds (hin hw : w ∈ Metric.ball c ε)
      rw [← he]
      exact ((Complex.differentiableOn_dslope hnh).mpr an.differentiableOn w (hin hw)).differentiableAt hnh
    · exact (differentiableAt_dslope_of_ne he).mpr hwg.1.differentiableAt
  refine ⟨(hds.div
    (by fun_prop : DifferentiableAt ℂ (fun u : ℂ => (t : ℂ) + u) w) (norm_pos_iff.mp hpos)), ?_⟩
  have ht2 : 0 < 1+t^2 := by positivity
  rw [← div_eq_mul_inv, le_div_iff₀ ht2]
  by_cases near : dist (t : ℂ) c < 2*r
  · have sub : Metric.ball (t : ℂ) (4*r) ⊆ Metric.ball c ε :=
      Metric.ball_subset_ball' (by dsimp [r] at near ⊢; linarith)
    have htc : dist (t : ℂ) c < ε := near.trans (by dsimp [r]; linarith)
    have hwt : w ∈ Metric.ball (t : ℂ) (4*r) := by
      have := dist_triangle_right w (t : ℂ) c
      change dist w c < r at hw
      change dist w ↑t < 4*r
      linarith
    have maps : MapsTo B (Metric.ball (t : ℂ) (4*r)) (Metric.closedBall (B t) (2*L)) := by
      intro u hu
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith [(good (sub hu)).2.1, (good htc).2.1])
    have hn := Complex.norm_dslope_le_div_of_mapsTo_ball
      (show DifferentiableOn ℂ B (Metric.ball (t : ℂ) (4*r)) from
        fun u hu => (good (sub hu)).1.differentiableAt.differentiableWithinAt) maps hwt
    have hreg : ‖regF B w t‖ ≤ N := by
      rw [regF, norm_div]; dsimp only [N]; gcongr
    have htlt : t ≤ x+2*r := by
      have H := re_le_norm ((t : ℂ) - c)
      rw [dist_eq_norm] at near
      simp only [c, sub_re, ofReal_re] at H
      linarith
    have hs : 1+t^2 ≤ 1+(x+2*r)^2 := by gcongr
    exact (mul_le_mul hreg hs ht2.le hN).trans (by dsimp only [J]; linarith)
  · have htw : r ≤ ‖(t : ℂ) - w‖ := by
      have H := dist_triangle (t : ℂ) w c
      change dist w c < r at hw
      rw [← dist_eq_norm]
      linarith [le_of_not_gt near]
    have hn : w ≠ (t : ℂ) := by rintro rfl; simp at htw; linarith
    let D := ‖(t : ℂ)^2-w^2‖
    have hlow : d ≤ D := by
      dsimp only [D, d]
      rw [sq_sub_sq, norm_mul]
      simpa [mul_comm] using mul_le_mul htw hnum (half_pos hx).le (norm_nonneg _)
    have hD := hd.trans_le hlow
    have hwr : ‖w‖ ≤ R := by
      have H := dist_triangle w c 0
      simp only [dist_zero_right] at H
      change dist w c < r at hw
      dsimp [R]; linarith
    have htD : t^2 ≤ D + R^2 := by
      have H := norm_add_le ((t:ℂ)^2-w^2) (w^2)
      rw [sub_add_cancel, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs] at H
      exact H.trans (add_le_add_right (show ‖w^2‖ ≤ R^2 by rw [norm_pow]; gcongr) _)
    have hcst : 1+t^2 ≤ (1+(1+R^2)/d)*D := by
      have H := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ (1+R^2)/d)
      rw [div_mul_cancel₀ _ hd.ne'] at H
      linarith
    have htop : ‖B t - B w‖ ≤ C+L := by
      apply (norm_sub_le _ _).trans
      rw [hmatch _ ht, Complex.norm_real, Real.norm_eq_abs]
      linarith [hC t ht, hwg.2.1]
    rw [regF_eq hn, norm_div, div_mul_eq_mul_div, div_le_iff₀ hD]
    have H := mul_le_mul htop hcst ht2.le (by positivity)
    dsimp only [K] at *
    nlinarith [mul_nonneg hJ hD.le]

lemma extended_rotated {h : ℝ} (hc : 0 < Real.cos h) (w : ℂ) :
    extended h (I*w) = cexp (-(I*w) + dataExt h w + (2*(I*w)/↑Real.pi) *
      ∫ t : ℝ in Ioi 0, regF (dataExt h) w t) := by
  have E : -I * (I * w) = w := by rw [← mul_assoc]; simp
  unfold extended
  simp only [E]
  congr 2
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [regF_ae (fun _ ht => dataExt_real hc ht) w] with t ht
  rw [ht, kernel]
  simp only [mul_pow, I_sq, neg_one_mul]
  rw [← sub_eq_neg_add]
  ring

lemma extended_axis_analytic {h : ℝ} (hc : 0 < Real.cos h) {x : ℝ} (hx : 0 < x) :
    AnalyticAt ℂ (extended h) (I*x) := by
  have hB := dataExt_analytic hc hx
  have hA := reg_integral_analytic (data_meas h) (fun t _ => data_abs h t)
    (fun t ht => dataExt_real hc ht) hx hB
  have rot : AnalyticAt ℂ (fun w => extended h (I*w)) (x : ℂ) := by
    simp_rw [extended_rotated hc]
    have hi : AnalyticAt ℂ (fun w : ℂ => I*w) (x : ℂ) := analyticAt_const.mul analyticAt_id
    exact ((hi.neg.add hB).add (((analyticAt_const.mul hi).div_const).mul hA)).cexp
  have inv : -I * (I * (x : ℂ)) = x := by rw [← mul_assoc]; simp
  rw [← inv] at rot
  have H := rot.comp (show AnalyticAt ℂ (fun z : ℂ => -I*z) (I * x) from analyticAt_const.mul analyticAt_id)
  simpa [Function.comp_def, ← mul_assoc] using H

lemma extension (h : ℝ) (hh : 0 < h) (hh' : h < Real.pi / 2) :
    ∃ U g, IsOpen U ∧ puncturedQuadrant ⊆ U ∧ DifferentiableOn ℂ g U ∧
      EqOn g (exhibitedFunction h) puncturedQuadrant := by
  have hc := Real.cos_pos_of_mem_Ioo (show h ∈ Ioo (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith [Real.pi_pos], hh'⟩)
  have both {z : ℂ} (hz : z ∈ puncturedQuadrant) :
      AnalyticAt ℂ (extended h) z ∧ extended h z = exhibitedFunction h z := by
    have him := arg_nonneg_iff.mp hz.2.1
    have hre := abs_arg_le_pi_div_two_iff.mp (by rw [abs_of_nonneg hz.2.1]; exact hz.2.2 : |z.arg| ≤ Real.pi / 2)
    rcases hre.eq_or_lt with he | hp
    · have heq : z = I * (z.im : ℂ) := by apply Complex.ext <;> simp [← he]
      have hpos : 0 < z.im := him.lt_of_ne (by intro H; apply hz.1; apply Complex.ext <;> simp [← he, ← H])
      exact heq ▸ ⟨extended_axis_analytic hc hpos, extended_axis hc hpos⟩
    · refine ⟨?_, (extended_interior h hp).trans (interior_formula h hp).symm⟩
      have A := schwarz_analytic (data_meas h) (fun t _ => data_abs h t) hp
      apply ((analyticAt_id.neg.add A).cexp).congr
      filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hp] with w hw
      exact (extended_interior h hw).symm
  exact ⟨_, extended h, isOpen_analyticAt ℂ _, fun _ hz => (both hz).1,
    fun _ hz => hz.differentiableAt.differentiableWithinAt, fun _ hz => (both hz).2⟩

lemma boundary_eq (h : ℝ) (hh : 0 < h) (hh' : h < Real.pi / 2) (x : ℝ) (hx : 0 < x) :
    2 * ‖exhibitedFunction h (I * ↑x)‖ ^ 2 =
      ‖exhibitedFunction h (cexp (I * ↑h) * ↑x)‖ ^ 2 + 1 := by
  have hc := Real.cos_pos_of_mem_Ioo (show h ∈ Ioo (-(Real.pi/2)) (Real.pi/2) by
    exact ⟨by linarith [Real.pi_pos], hh'⟩)
  have hz : 0 < (cexp (I * ↑h) * ↑x).re := by rw [ray_re]; positivity
  rw [norm_axis, interior_formula h hz, norm_exp, data_fixed h hc x hx]
  simp only [boundaryStep, add_re, neg_re, ray_re]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.exp_log (by positivity)]
  ring

end OMA.P299915

theorem OMA.solution : type_of% @OMA.S_mo_299915.main := by
  intro h hh hh'
  exact ⟨P299915.extension h hh hh', P299915.nonconstant h,
    fun x _ => by rw [P299915.real_formula]; rfl, P299915.boundary_eq h hh hh'⟩
