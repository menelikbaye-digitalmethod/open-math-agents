import OMAStatements.S_mo_351929

open Polynomial Finset MeasureTheory Real
open scoped Interval

namespace LegendreApproximation

private noncomputable def poly (n : ℕ) : ℝ[X] := (shiftedLegendre n).map (Int.castRingHom ℝ)
private def eigenvalue (n : ℕ) : ℝ := (n : ℝ)*((n : ℝ)+1)

noncomputable def weight : ℝ[X] := X - X^2
private theorem coeff_poly (n k : ℕ) :
    (poly n).coeff k = (-1 : ℝ)^k * (n.choose k : ℝ) * ((n+k).choose n : ℝ) := by
  simp [poly, Polynomial.coeff_shiftedLegendre]

private theorem coeff_recurrence (n k : ℕ) :
    ((k : ℝ) + 1)^2 * (poly n).coeff (k+1) +
      (eigenvalue n - (k : ℝ) * (k+1)) * (poly n).coeff k = 0 := by
  by_cases hk : k ≤ n
  · have h₁ := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_succ_right_eq n k)
    push_cast [Nat.cast_sub hk] at h₁
    have h₂ := congrArg (fun x : ℕ => (x : ℝ)) (Nat.choose_mul_succ_eq (n+k) n)
    rw [show n+k+1-n = k+1 by omega] at h₂
    push_cast at h₂
    rw [coeff_poly, coeff_poly, pow_succ]
    calc
      _ = -((-1 : ℝ)^k) * ((n.choose (k+1) : ℝ) * ((k : ℝ)+1)) *
          (((n+k+1).choose n : ℝ) * ((k : ℝ)+1)) +
           (eigenvalue n - (k : ℝ) * (k+1)) *
             ((-1 : ℝ)^k * (n.choose k : ℝ) * ((n+k).choose n : ℝ)) := by
        rw [show n+(k+1) = n+k+1 by omega]; ring
      _ = 0 := by rw [h₁, ← h₂]; unfold eigenvalue; ring
  · have hnk : n < k := by omega
    simp [coeff_poly, Nat.choose_eq_zero_of_lt hnk,
      Nat.choose_eq_zero_of_lt (by omega : n < k+1)]

private theorem coeff_xsq_deriv (p : ℝ[X]) (k : ℕ) :
    (X^2 * derivative p).coeff (k+1) = p.coeff k * (k : ℝ) := by
  cases k with
  | zero => simp [pow_two, mul_assoc, coeff_X_mul]
  | succ k => simp [pow_two, mul_assoc, coeff_X_mul, coeff_derivative]

private theorem equation (n : ℕ) :
    derivative (weight * derivative (poly n)) = -(C (eigenvalue n) * poly n) := by
  apply eq_neg_of_add_eq_zero_left
  ext k
  simp only [coeff_add, coeff_zero, coeff_derivative, weight, sub_mul, coeff_sub,
    coeff_X_mul, coeff_xsq_deriv, coeff_C_mul]
  linear_combination coeff_recurrence n k

private theorem poly_degree (n : ℕ) : (poly n).natDegree = n := by
  unfold poly
  rw [natDegree_map_eq_of_injective (Int.castRingHom ℝ).injective_int, natDegree_shiftedLegendre]

private theorem poly_coeff_top (n : ℕ) : (poly n).coeff n ≠ 0 := by
  rw [coeff_poly]
  simp [Nat.choose_ne_zero (show n ≤ n+n by omega)]

private theorem poly_zero : poly 0 = 1 := by simp [poly,shiftedLegendre]

private noncomputable def innerIntegral (p q : ℝ[X]) : ℝ := ∫ x in (0:ℝ)..1, p.eval x*q.eval x

private noncomputable def energyIntegral (p q : ℝ[X]) : ℝ :=
  ∫ x in (0:ℝ)..1, weight.eval x*p.derivative.eval x*q.derivative.eval x

private theorem green (p q : ℝ[X]) :
    energyIntegral p q = -innerIntegral p (derivative (weight*derivative q)) := by
  let r := weight*q.derivative
  let f := p*r
  have hd (x : ℝ) : HasDerivAt f.eval
      (weight.eval x*p.derivative.eval x*q.derivative.eval x+p.eval x*r.derivative.eval x) x := by
    refine (f.hasDerivAt x).congr_deriv ?_
    simp only [f,derivative_mul,eval_add,eval_mul,r]
    ring
  have h₁ : IntervalIntegrable (fun x : ℝ => weight.eval x*p.derivative.eval x*q.derivative.eval x) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => weight.eval x*p.derivative.eval x*q.derivative.eval x)).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun x : ℝ => p.eval x*r.derivative.eval x) volume 0 1 :=
    (by fun_prop : Continuous (fun x : ℝ => p.eval x*r.derivative.eval x)).intervalIntegrable 0 1
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (h₁.add h₂)
  rw [intervalIntegral.integral_add h₁ h₂] at hi
  have hzero : f.eval 1 - f.eval 0 = 0 := by simp [f,r,weight]
  rw [hzero] at hi
  change energyIntegral p q + innerIntegral p r.derivative = 0 at hi
  linarith only [hi]

private theorem inner_symm (p q : ℝ[X]) : innerIntegral p q=innerIntegral q p := by
  simp only [innerIntegral]
  congr 1
  funext x
  ring

private theorem energy_symm (p q : ℝ[X]) : energyIntegral p q=energyIntegral q p := by
  simp only [energyIntegral]
  congr 1
  funext x
  ring

private theorem inner_add_right (p a b : ℝ[X]) :
    innerIntegral p (a+b)=innerIntegral p a+innerIntegral p b := by
  simp only [innerIntegral,eval_add,mul_add]
  exact intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => p.eval x*a.eval x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun x : ℝ => p.eval x*b.eval x)).intervalIntegrable 0 1)

private theorem inner_coefficient_right (p q : ℝ[X]) (a : ℝ) :
    innerIntegral p (C a*q)=a*innerIntegral p q := by
  have he : (fun x : ℝ => p.eval x*((C a*q).eval x)) = fun x => a*(p.eval x*q.eval x) := by
    funext x; simp only [eval_mul,eval_C]; ring
  unfold innerIntegral
  rw [he,intervalIntegral.integral_const_mul]

private theorem energy_add_right (p a b : ℝ[X]) :
    energyIntegral p (a+b)=energyIntegral p a+energyIntegral p b := by
  simp only [energyIntegral,derivative_add,eval_add,mul_add]
  exact intervalIntegral.integral_add
    ((by fun_prop : Continuous (fun x : ℝ => weight.eval x*p.derivative.eval x*a.derivative.eval x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous (fun x : ℝ => weight.eval x*p.derivative.eval x*b.derivative.eval x)).intervalIntegrable 0 1)

private theorem energy_coefficient_right (p q : ℝ[X]) (a : ℝ) :
    energyIntegral p (C a*q)=a*energyIntegral p q := by
  have he : (fun x : ℝ => weight.eval x*p.derivative.eval x*(derivative (C a*q)).eval x) =
      fun x => a*(weight.eval x*p.derivative.eval x*q.derivative.eval x) := by
    funext x; simp only [derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,eval_C]; ring
  unfold energyIntegral
  rw [he,intervalIntegral.integral_const_mul]

private theorem eigen_energy (p : ℝ[X]) (j : ℕ) :
    energyIntegral p (poly j)=eigenvalue j*innerIntegral p (poly j) := by
  rw [green,equation]
  have he : -(C (eigenvalue j)*poly j)=C (-eigenvalue j)*poly j := by simp
  rw [he,inner_coefficient_right]
  ring

private theorem orthogonal {i j : ℕ} (h : i ≠ j) : innerIntegral (poly i) (poly j)=0 := by
  have hi := eigen_energy (poly j) i
  have hj := eigen_energy (poly i) j
  rw [inner_symm _ (poly i),energy_symm _ (poly i)] at hi
  have hfactor : (eigenvalue j-eigenvalue i)*innerIntegral (poly i) (poly j)=0 := by
    rw [sub_mul,← hi,← hj,sub_self]
  have hne : eigenvalue j ≠ eigenvalue i := by
    unfold eigenvalue
    intro he
    have H : ((j:ℝ)-i)*((j:ℝ)+i+1)=0 := by nlinarith only [he]
    rcases mul_eq_zero.mp H with H|H
    · exact h (by exact_mod_cast (sub_eq_zero.mp H).symm)
    · exact (show 0 < (j:ℝ)+i+1 by positivity).ne' H
  exact (mul_eq_zero.mp hfactor).resolve_left (sub_ne_zero.mpr hne)

private theorem leading_split (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n+1) :
    ∃ (a : ℝ) (r : ℝ[X]), r.natDegree ≤ n ∧ p=C a*poly (n+1)+r := by
  let a := p.coeff (n+1)/(poly (n+1)).coeff (n+1)
  let r := p-C a*poly (n+1)
  refine ⟨a,r,?_,by dsimp [r]; ring⟩
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  have hr := natDegree_sub_le_of_le (m:=n+1) (n:=n+1) hp
    ((natDegree_C_mul_le a (poly (n+1))).trans (poly_degree (n+1)).le)
  by_cases hj' : j=n+1
  · subst j
    rw [show r=p-C a*poly (n+1) from rfl,coeff_sub,coeff_C_mul]
    dsimp [a]
    rw [div_mul_cancel₀ _ (poly_coeff_top (n+1)),sub_self]
  · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (by simpa using hr) (by omega))

private theorem orthogonal_lower {n : ℕ} (p : ℝ[X]) (hp : p.natDegree ≤ n) :
    ∀ j>n, innerIntegral (poly j) p=0 := by
  induction n generalizing p with
  | zero =>
    intro j hj
    rw [eq_C_coeff_zero_iff_natDegree_eq_zero.mpr (le_antisymm hp (Nat.zero_le _))]
    rw [show C (p.coeff 0) = C (p.coeff 0)*poly 0 by simp [poly_zero],inner_coefficient_right]
    rw [orthogonal (by omega : j≠0),mul_zero]
  | succ n ih =>
    intro j hj
    obtain ⟨a,r,hr,he⟩ := leading_split p hp
    rw [he,inner_add_right,inner_coefficient_right,orthogonal (by omega : j≠n+1),ih r hr j (by omega)]
    ring

private theorem inner_self_nonneg (p : ℝ[X]) : 0 ≤ innerIntegral p p := by
  unfold innerIntegral
  exact intervalIntegral.integral_nonneg (by norm_num) fun x _ => mul_self_nonneg _

private theorem energy_degree (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    energyIntegral p p ≤ eigenvalue n*innerIntegral p p := by
  induction n generalizing p with
  | zero =>
    rw [eq_C_coeff_zero_iff_natDegree_eq_zero.mpr (le_antisymm hp (Nat.zero_le _))]
    simp [energyIntegral,eigenvalue]
  | succ n ih =>
    obtain ⟨a,r,hr,he⟩ := leading_split p hp
    let q := poly (n+1)
    have hic : innerIntegral q r=0 := orthogonal_lower r hr (n+1) (by omega)
    have hie : innerIntegral r q=0 := (inner_symm _ _).trans hic
    have hec : energyIntegral r q=0 := by rw [show q=poly (n+1) from rfl,eigen_energy,hie,mul_zero]
    have hec' : energyIntegral q r=0 := (energy_symm _ _).trans hec
    have hb : energyIntegral r r ≤ eigenvalue (n+1)*innerIntegral r r :=
      (ih r hr).trans (mul_le_mul_of_nonneg_right (by unfold eigenvalue; push_cast; nlinarith) (inner_self_nonneg r))
    change p=C a*q+r at he
    have hI : innerIntegral p p = a^2*innerIntegral q q+innerIntegral r r := by
      rw [he,inner_add_right,inner_symm (C a*q+r) (C a*q),inner_symm (C a*q+r) r]
      simp only [inner_add_right,inner_coefficient_right,inner_symm (C a*q) q,inner_symm (C a*q) r,inner_coefficient_right,hie]
      ring
    have hE : energyIntegral p p = a^2*energyIntegral q q+energyIntegral r r := by
      rw [he,energy_add_right,energy_symm (C a*q+r) (C a*q),energy_symm (C a*q+r) r]
      simp only [energy_add_right,energy_coefficient_right,energy_symm (C a*q) q,energy_symm (C a*q) r,energy_coefficient_right,hec]
      ring
    rw [hI,hE,show energyIntegral q q=eigenvalue (n+1)*innerIntegral q q from eigen_energy q (n+1)]
    linarith only [hb]


open Set Filter

private noncomputable def gauss (y : ℝ) : ℝ := Real.exp (-y^2)

/-- The CDF associated with density `exp (-y^2) / sqrt π`. -/
noncomputable def gaussianCDF (y : ℝ) : ℝ := 1/2+(∫ x in (0:ℝ)..y, gauss x)/Real.sqrt Real.pi

private theorem gauss_cont : Continuous gauss := by unfold gauss; fun_prop

private theorem gauss_int : Integrable gauss volume := by
  change Integrable (fun y : ℝ => Real.exp (-y^2)) volume
  simpa only [neg_one_mul] using integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)

private theorem gauss_pos (y : ℝ) : 0 < gauss y := Real.exp_pos _

private theorem cdf_deriv (y : ℝ) : HasDerivAt gaussianCDF (gauss y/Real.sqrt Real.pi) y := by
  have h := (intervalIntegral.integral_hasDerivAt_right (a:=0) (b:=y)
    (gauss_cont.intervalIntegrable 0 y) (gauss_cont.stronglyMeasurableAtFilter _ _) gauss_cont.continuousAt).div_const (Real.sqrt Real.pi)
  exact h.const_add (1/2)

private theorem cdf_cont : Continuous gaussianCDF := continuous_iff_continuousAt.mpr fun y => (cdf_deriv y).continuousAt

private theorem cdf_mono : StrictMono gaussianCDF := by
  apply strictMono_of_deriv_pos
  intro y
  rw [(cdf_deriv y).deriv]
  exact div_pos (gauss_pos y) (Real.sqrt_pos.mpr Real.pi_pos)

private theorem cdf_zero : gaussianCDF 0 = 1/2 := by simp [gaussianCDF]

private theorem cdf_complement {y : ℝ} (hy : 0 ≤ y) :
    1-gaussianCDF y=(∫ x in Set.Ioi y, gauss x)/(Real.sqrt Real.pi) := by
  have hi : (∫ x in Set.Ioi (0:ℝ), gauss x) = Real.sqrt Real.pi/2 := by
    simpa only [gauss,neg_one_mul,div_one] using integral_gaussian_Ioi 1
  have hsplit := intervalIntegral.integral_Ioi_sub_Ioi (μ:=volume) (gauss_int.integrableOn (s:=Set.Ioi 0)) hy
  rw [hi] at hsplit
  unfold gaussianCDF
  rw [← hsplit]
  have hR : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hR]
  ring

private theorem gauss_tail_lower {y : ℝ} (hy : 0 ≤ y) :
    gauss (y+1)/(Real.sqrt Real.pi) ≤ 1-gaussianCDF y := by
  rw [cdf_complement hy]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  have hle : y≤y+1 := by linarith
  have h : (∫ x in y..y+1, gauss (y+1)) ≤ ∫ x in y..y+1, gauss x := by
    apply intervalIntegral.integral_mono_on hle (continuous_const.intervalIntegrable _ _)
      (gauss_cont.intervalIntegrable _ _)
    intro x hx
    unfold gauss
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (pow_le_pow_left₀ (hy.trans hx.1) hx.2 2)
  have hconst : (∫ x in y..y+1, gauss (y+1))=gauss (y+1) := by
    rw [intervalIntegral.integral_const,smul_eq_mul,show y+1-y=1 by ring,one_mul]
  rw [hconst] at h
  rw [intervalIntegral.integral_of_le hle] at h
  refine h.trans (setIntegral_mono_set (gauss_int.integrableOn (s:=Set.Ioi y)) ?_ ?_)
  · exact Filter.Eventually.of_forall fun x => (gauss_pos x).le
  · exact Filter.Eventually.of_forall fun x hx => hx.1

private theorem cdf_half_le {y : ℝ} (hy : 0 ≤ y) : (1/2:ℝ) ≤ gaussianCDF y := by
  rw [← cdf_zero]
  exact cdf_mono.monotone hy

private theorem cdf_lt_one {y : ℝ} (hy : 0 ≤ y) : gaussianCDF y < 1 :=
  sub_pos.mp ((div_pos (gauss_pos (y+1)) (Real.sqrt_pos.mpr Real.pi_pos)).trans_le (gauss_tail_lower hy))

private theorem log_tail_upper {y : ℝ} (hy : 0 ≤ y) :
    -Real.log (1-gaussianCDF y) ≤ (y+1)^2+Real.log (Real.sqrt Real.pi) := by
  have hpos := div_pos (gauss_pos (y+1)) (Real.sqrt_pos.mpr Real.pi_pos)
  have h := Real.log_le_log hpos (gauss_tail_lower hy)
  rw [Real.log_div (gauss_pos _).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',gauss,Real.log_exp] at h
  linarith only [h]

open Set Filter

/-- Lebesgue measure on the unit interval. -/
noncomputable def unitMeasure : Measure ℝ := volume.restrict (Set.Ioc 0 1)

private theorem continuous_memLp_unit {f : ℝ→ℝ} (hf : Continuous f) : MemLp f 2 unitMeasure := by
  let : IsFiniteMeasure unitMeasure := ⟨by simp [unitMeasure,Real.volume_Ioc]⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  rw [unitMeasure,ae_restrict_iff' measurableSet_Ioc]
  exact Filter.Eventually.of_forall fun x hx => hC x (Set.Ioc_subset_Icc_self hx)

private theorem lpNorm_two_sq {f : ℝ→ℝ} (hf : MemLp f 2 unitMeasure) :
    (lpNorm f 2 unitMeasure)^2 = ∫ x, f x^2 ∂unitMeasure := by
  have he := lpNorm_eq_integral_norm_rpow_toReal (p:=(2:ENNReal)) (by norm_num) (by norm_num) hf.aestronglyMeasurable
  have hnon : 0 ≤ ∫ x, f x^2 ∂unitMeasure := integral_nonneg fun x => sq_nonneg _
  have hS : lpNorm f 2 unitMeasure = Real.sqrt (∫ x, f x^2 ∂unitMeasure) := by
    rw [he,Real.sqrt_eq_rpow]
    norm_num [ENNReal.toReal_ofNat,Real.rpow_natCast,Real.norm_eq_abs,sq_abs]
  rw [hS,Real.sq_sqrt hnon]

private noncomputable def grad (p : ℝ[X]) (x : ℝ) : ℝ := Real.sqrt (weight.eval x)*p.derivative.eval x
private noncomputable def gradNorm (p : ℝ[X]) : ℝ := lpNorm (grad p) 2 unitMeasure

private theorem grad_mem (p : ℝ[X]) : MemLp (grad p) 2 unitMeasure :=
  continuous_memLp_unit (by unfold grad; fun_prop)

private theorem grad_sub (p q : ℝ[X]) : grad (p-q)=grad p-grad q := by
  funext x
  simp only [grad,derivative_sub,eval_sub,Pi.sub_apply,mul_sub]

private theorem grad_zero : gradNorm 0=0 := by
  have he : grad 0=0 := by funext x; simp [grad]
  simp [gradNorm,he]

private theorem grad_triangle (p q r : ℝ[X]) :
    gradNorm (p-r) ≤ gradNorm (p-q)+gradNorm (q-r) := by
  simpa only [gradNorm,grad_sub] using
    lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h:=grad r) (grad_mem p) (grad_mem q) (by norm_num)

private theorem grad_sq (p : ℝ[X]) : gradNorm p^2=energyIntegral p p := by
  rw [gradNorm,lpNorm_two_sq (grad_mem p)]
  unfold energyIntegral unitMeasure
  rw [intervalIntegral.integral_of_le (by norm_num)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have h : 0 ≤ weight.eval x := by
    simp only [weight,eval_sub,eval_X,eval_pow]
    nlinarith only [mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)]
  change (Real.sqrt (weight.eval x)*p.derivative.eval x)^2 = _
  rw [mul_pow,Real.sq_sqrt h]
  ring

private theorem lp_eval_sq (p : ℝ[X]) : (lpNorm p.eval 2 unitMeasure)^2=innerIntegral p p := by
  rw [lpNorm_two_sq (continuous_memLp_unit p.continuous),innerIntegral,intervalIntegral.integral_of_le (by norm_num)]
  simp only [unitMeasure,pow_two]

private theorem grad_le_degree (p : ℝ[X]) {n : ℕ} (hp : p.natDegree ≤ n) :
    gradNorm p ≤ ((n:ℝ)+1)*lpNorm p.eval 2 unitMeasure := by
  have hA := energy_degree p hp
  rw [← grad_sq,← lp_eval_sq] at hA
  have hB : eigenvalue n ≤ ((n:ℝ)+1)^2 := by
    unfold eigenvalue
    nlinarith only [show (0:ℝ) ≤ n by positivity]
  have h := hA.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))
  rw [← mul_pow] at h
  have h₀ : 0 ≤ gradNorm p := lpNorm_nonneg
  have h₁ : 0 ≤ ((n:ℝ)+1)*lpNorm p.eval 2 unitMeasure := mul_nonneg (by positivity) lpNorm_nonneg
  simpa only [abs_of_nonneg h₀,abs_of_nonneg h₁] using (sq_le_sq.mp h)

private theorem eval_sub_function (p q : ℝ[X]) : (p-q).eval=p.eval-q.eval := by
  funext x
  exact eval_sub p q x

private theorem degree_dyadic_diff {q : ℕ→ℝ[X]} (hd : ∀j, (q j).natDegree ≤ 2^j) (j : ℕ) :
    (q (j+1)-q j).natDegree ≤ 2^(j+1) :=
  (natDegree_sub_le _ _).trans (max_le (hd (j+1)) ((hd j).trans (by rw [pow_succ]; omega)))

private theorem gradient_step {q : ℕ→ℝ[X]} {f : ℝ→ℝ} (hf : MemLp f 2 unitMeasure)
    (hd : ∀j, (q j).natDegree ≤ 2^j) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r < 1)
    (he : ∀j, lpNorm ((q j).eval-f) 2 unitMeasure ≤ C*(r/2)^j) (j : ℕ) :
    gradNorm (q (j+1)-q j) ≤ 6*C*r^j := by
  have hdg := grad_le_degree (q (j+1)-q j) (degree_dyadic_diff hd j)
  rw [eval_sub_function] at hdg
  have htri := lpNorm_sub_le_lpNorm_sub_add_lpNorm_sub (h:=(q j).eval)
    (continuous_memLp_unit (q (j+1)).continuous) hf (by norm_num : (1:ENNReal) ≤ 2)
  rw [lpNorm_sub_comm f (q j).eval] at htri
  have heval : lpNorm ((q (j+1)).eval-(q j).eval) 2 unitMeasure ≤ 2*C*(r/2)^j := by
    refine htri.trans ((add_le_add (he _) (he _)).trans ?_)
    rw [pow_succ]
    have hp : C*(r/2)^j ≥ 0 := mul_nonneg hC (pow_nonneg (by positivity) _)
    nlinarith only [mul_nonneg hp (show 0 ≤ 1-r/2 by linarith)]
  have hnum : ((2^(j+1):ℕ):ℝ)+1 ≤ 3*(2:ℝ)^j := by
    push_cast
    rw [pow_succ]
    have hn : (1:ℝ) ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
    linarith
  refine hdg.trans ((mul_le_mul hnum heval lpNorm_nonneg (by positivity)).trans_eq ?_)
  rw [div_pow]
  have htwo : (2:ℝ)^j≠0 := by positivity
  field_simp [htwo]
  ring

private theorem gradient_tail {q : ℕ→ℝ[X]} {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r<1)
    (hs : ∀ j, gradNorm (q (j+1)-q j) ≤ 6*C*r^j) (K m : ℕ) :
    gradNorm (q (K+m)-q K) ≤ 6*C*r^K/(1-r) := by
  have hden := sub_pos.mpr hr1
  have h : ∀ m : ℕ, gradNorm (q (K+m)-q K) ≤ 6*C*(r^K-r^(K+m))/(1-r) := by
    intro j
    induction j with
    | zero => simp [grad_zero]
    | succ j ih =>
      have ht := grad_triangle (q (K+j+1)) (q (K+j)) (q K)
      change gradNorm (q (K+j+1)-q K) ≤ _
      refine ht.trans ((add_le_add (hs (K+j)) ih).trans_eq ?_)
      rw [show K+(j+1)=K+j+1 by omega, pow_succ r (K+j)]
      field_simp [hden.ne']
      ring
  refine (h m).trans (div_le_div_of_nonneg_right ?_ hden.le)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (pow_nonneg hr _)) (by positivity)

private theorem weight_eval_eq (x : ℝ) : weight.eval x = x*(1-x) := by
  simp only [weight,eval_sub,eval_X,eval_pow]
  ring

private theorem inverse_gap_integral {a b : ℝ} (hab : a ≤ b) (hb : b<1) :
    ∫ x in a..b, (1-x)⁻¹ = Real.log (1-a)-Real.log (1-b) := by
  let f : ℝ→ℝ := fun x => -Real.log (1-x)
  have hd (x : ℝ) (hx : x∈Set.uIcc a b) : HasDerivAt f ((1-x)⁻¹) x := by
    rw [Set.uIcc_of_le hab] at hx
    have hl := ((hasDerivAt_id x).const_sub (1:ℝ)).log (sub_pos.mpr (hx.2.trans_lt hb)).ne'
    simpa [f,Pi.neg_def,div_eq_mul_inv] using hl.neg
  have hi : IntervalIntegrable (fun x : ℝ => (1-x)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    apply (show ContinuousOn (fun x : ℝ => 1-x) (Set.uIcc a b) by fun_prop).inv₀
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (sub_pos.mpr (hx.2.trans_lt hb)).ne'
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  calc
    _ = f b-f a := h
    _ = _ := by dsimp [f]; ring

private theorem oscillation_le (p : ℝ[X]) {a b : ℝ} (ha : 1/2 ≤ a) (hab : a ≤ b) (hb : b<1)
    {L : ℝ} (hL : 0<L) :
    p.eval b-p.eval a ≤ L/2*gradNorm p^2+(-Real.log (1-b))/L := by
  let e (x : ℝ) := weight.eval x*(p.derivative.eval x)^2
  let h (x : ℝ) := (1-x)⁻¹/L
  have he : Continuous e := by dsimp [e]; fun_prop
  have hh : ContinuousOn h (Set.uIcc a b) := by
    unfold h
    apply ContinuousOn.div_const
    apply (show ContinuousOn (fun x : ℝ => 1-x) (Set.uIcc a b) by fun_prop).inv₀
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    exact (sub_pos.mpr (hx.2.trans_lt hb)).ne'
  have hpoint (x : ℝ) (hx : x∈Set.Icc a b) : p.derivative.eval x ≤ L/2*e x+h x := by
    let w := weight.eval x
    let d := p.derivative.eval x
    have hx0 : 1/2 ≤ x := ha.trans hx.1
    have hx1 : x<1 := hx.2.trans_lt hb
    have hw : w = x*(1-x) := weight_eval_eq x
    have hw0 : 0<w := by rw [hw]; exact mul_pos (by linarith) (sub_pos.mpr hx1)
    have hw' : 1-x ≤ 2*w := by
      rw [hw]
      nlinarith only [mul_nonneg (show 0 ≤ 2*x-1 by linarith) (sub_pos.mpr hx1).le]
    have hyoung : d ≤ L/2*w*d^2+1/(2*L*w) := by
      have hd : 0 < 2*L*w := by positivity
      apply le_of_sub_nonneg
      apply nonneg_of_mul_nonneg_right _ hd
      have eq : (L/2*w*d^2+1/(2*L*w)-d)*(2*L*w) = (L*w*d-1)^2 := by
        field_simp [hL.ne',hw0.ne']
        ring
      rw [mul_comm (2*L*w),eq]
      exact sq_nonneg _
    have hgap : 1/(2*L*w) ≤ (1-x)⁻¹/L := by
      rw [← one_div,div_div]
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (by nlinarith only [mul_le_mul_of_nonneg_left hw' hL.le])
    dsimp [e,h]
    have hres := hyoung.trans (add_le_add le_rfl hgap)
    simpa only [w,d,mul_assoc] using hres
  have he' : (∫ x in (0:ℝ)..1, e x)=gradNorm p^2 := by
    rw [grad_sq]
    have eq : e = fun x => weight.eval x*p.derivative.eval x*p.derivative.eval x := by
      funext x; dsimp [e]; ring
    rw [eq,energyIntegral]
  have hloc : (∫ x in a..b, e x) ≤ ∫ x in (0:ℝ)..1, e x := by
    apply intervalIntegral.integral_mono_interval (show (0:ℝ) ≤ a by linarith) hab hb.le
    · have hq : 0 ≤ᵐ[volume.restrict (Set.Ioc (0:ℝ) 1)] e := by
        change ∀ᵐ x ∂volume.restrict (Set.Ioc (0:ℝ) 1), 0 ≤ e x
        rw [ae_restrict_iff' measurableSet_Ioc]
        exact Filter.Eventually.of_forall fun x hx => by
          dsimp [e]
          rw [weight_eval_eq]
          exact mul_nonneg (mul_nonneg hx.1.le (sub_nonneg.mpr hx.2)) (sq_nonneg _)
      exact hq
    · exact he.intervalIntegrable 0 1
  have hLog : (∫ x in a..b, h x) ≤ (-Real.log (1-b))/L := by
    unfold h
    rw [intervalIntegral.integral_div,inverse_gap_integral hab hb]
    apply div_le_div_of_nonneg_right _ hL.le
    have hlog := Real.log_nonpos (sub_pos.mpr (hab.trans_lt hb)).le (by linarith : 1-a ≤ 1)
    linarith only [hlog]
  have hFTC : ∫ x in a..b, p.derivative.eval x = p.eval b-p.eval a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => p.hasDerivAt x) (p.derivative.continuous.intervalIntegrable a b)
  rw [← hFTC]
  have hE : Continuous (fun x => L/2*e x) := continuous_const.mul he
  have hEi : IntervalIntegrable (fun x => L/2*e x) volume a b := hE.intervalIntegrable a b
  have hhi : IntervalIntegrable h volume a b := hh.intervalIntegrable
  have hI : (∫ x in a..b, p.derivative.eval x) ≤ ∫ x in a..b, (L/2*e x+h x) :=
    intervalIntegral.integral_mono_on hab (p.derivative.continuous.intervalIntegrable a b) (hEi.add hhi) hpoint
  rw [intervalIntegral.integral_add hEi hhi,
    intervalIntegral.integral_const_mul] at hI
  rw [he'] at hloc
  exact hI.trans (add_le_add (mul_le_mul_of_nonneg_left hloc (by positivity)) hLog)

private theorem good_sample {f : ℝ→ℝ} (hf : MemLp f 2 unitMeasure) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a<b) (hb : b ≤ 1) (herr : (lpNorm f 2 unitMeasure)^2 < b-a) :
    ∃ x ∈ Set.Ioo a b, |f x|<1 := by
  by_contra hn
  push Not at hn
  let g : ℝ→ℝ := (Set.Ioo a b).indicator fun _ => 1
  have hset : unitMeasure (Set.Ioo a b)=ENNReal.ofReal (b-a) := by
    have hs : Set.Ioo a b ⊆ Set.Ioc (0:ℝ) 1 := fun x hx => ⟨ha.trans_lt hx.1,hx.2.le.trans hb⟩
    rw [unitMeasure,Measure.restrict_apply measurableSet_Ioo,Set.inter_eq_left.mpr hs,Real.volume_Ioo]
  have hgi : Integrable g unitMeasure := by
    apply Integrable.indicator _ measurableSet_Ioo
    let : IsFiniteMeasure unitMeasure := ⟨by simp [unitMeasure,Real.volume_Ioc]⟩
    exact integrable_const 1
  have hle : g ≤ fun x => f x^2 := by
    intro x
    by_cases hx : x∈Set.Ioo a b
    · rw [show g x=1 from Set.indicator_of_mem hx _]
      have h := hn x hx
      have hs := pow_le_pow_left₀ (show (0:ℝ) ≤ 1 by norm_num) h 2
      simpa only [one_pow,sq_abs] using hs
    · rw [show g x=0 from Set.indicator_of_notMem hx _]
      exact sq_nonneg _
  have hi := integral_mono hgi hf.integrable_sq hle
  rw [← lpNorm_two_sq hf] at hi
  have hg : (∫ x, g x ∂unitMeasure)=b-a := by
    change (∫ x, (Set.Ioo a b).indicator (1 : ℝ→ℝ) x ∂unitMeasure)=b-a
    rw [integral_indicator_one measurableSet_Ioo,measureReal_def,hset,ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  rw [hg] at hi
  exact (not_le_of_gt herr) hi

private theorem no_dyadic_superlinear (f : ℝ→ℝ) (hf : MemLp f 2 unitMeasure)
    (hinv : ∀ y : ℝ, 0 ≤ y → f (gaussianCDF y)=y) (q : ℕ→ℝ[X])
    (hd : ∀ j, (q j).natDegree ≤ 2^j) {C r : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ r) (hr1 : r<1)
    (he : ∀ j, lpNorm ((q j).eval-f) 2 unitMeasure ≤ C*(r/2)^j) : False := by
  let B := 1+|Real.log (Real.sqrt Real.pi)|
  have hB : 1 ≤ B := by dsimp [B]; linarith only [abs_nonneg (Real.log (Real.sqrt Real.pi))]
  have hB0 : 0 < B := by linarith only [hB]
  have hcut : 0 < 1/(4*B) := by positivity
  have hlim : Tendsto (fun j : ℕ => 6*C*r^j/(1-r)) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hr hr1).const_mul (6*C)).div_const (1-r)
  obtain ⟨K,hK⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hcut))
  have hgrad (j : ℕ) (hj : K ≤ j) : gradNorm (q j-q K) ≤ 1/(4*B) := by
    have H := gradient_tail hC hr hr1 (gradient_step hf hd hC hr hr1 he) K (j-K)
    rw [Nat.add_sub_of_le hj] at H
    exact H.trans (hK K le_rfl).le
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact (Set.Icc (0:ℝ) 1)).exists_bound_of_continuousOn
    (q K).continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by norm_num))
  let Y := 4*M+10
  have hY : 1 ≤ Y := by dsimp [Y]; linarith only [hM0]
  let a := gaussianCDF 0
  let b := gaussianCDF 1
  let u := gaussianCDF Y
  let v := gaussianCDF (Y+1)
  have hab : a<b := cdf_mono (by norm_num)
  have huv : u<v := cdf_mono (by linarith)
  have ha0 : 0 ≤ a := by rw [show a=1/2 from cdf_zero]; norm_num
  have hu0 : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/2).trans (cdf_half_le (by linarith only [hY]))
  have hb1 : b ≤ 1 := (cdf_lt_one (by norm_num : (0:ℝ) ≤ 1)).le
  have hv1 : v<1 := cdf_lt_one (by linarith only [hY])
  have hsize : 0 < min (b-a) (v-u) := lt_min (sub_pos.mpr hab) (sub_pos.mpr huv)
  have htend : Tendsto (fun j : ℕ => (C*(r/2)^j)^2) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ r/2 by positivity)
      (show r/2 < 1 by linarith only [hr1])
    simpa using (h.const_mul C).pow 2
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (htend.eventually (gt_mem_nhds hsize))
  let j := max K J
  have hj : K ≤ j := le_max_left _ _
  have hsmall : (lpNorm ((q j).eval-f) 2 unitMeasure)^2 < min (b-a) (v-u) :=
    (pow_le_pow_left₀ lpNorm_nonneg (he j) 2).trans_lt (hJ j (le_max_right _ _))
  have hqf : MemLp ((q j).eval-f) 2 unitMeasure := (continuous_memLp_unit (q j).continuous).sub hf
  obtain ⟨x,hx,hxq⟩ := good_sample hqf ha0 hab hb1 (hsmall.trans_le (min_le_left _ _))
  obtain ⟨z,hz,hzq⟩ := good_sample hqf hu0 huv hv1.le (hsmall.trans_le (min_le_right _ _))
  obtain ⟨w,hw,hwx⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) cdf_cont.continuousOn
    (show x ∈ Set.Icc (gaussianCDF 0) (gaussianCDF 1) from ⟨hx.1.le,hx.2.le⟩)
  obtain ⟨y,hy,hyz⟩ := intermediate_value_Icc (show Y ≤ Y+1 by linarith) cdf_cont.continuousOn
    (show z ∈ Set.Icc (gaussianCDF Y) (gaussianCDF (Y+1)) from ⟨hz.1.le,hz.2.le⟩)
  have hfx : f x=w := by rw [← hwx,hinv w hw.1]
  have hfz : f z=y := by rw [← hyz,hinv y (by linarith only [hy.1,hY])]
  have hxa : 1/2 ≤ x := by rw [← cdf_zero]; exact hx.1.le
  have hxz : x ≤ z := hx.2.le.trans ((cdf_mono.monotone hY).trans hz.1.le)
  have hz1 : z<1 := hz.2.trans hv1
  have hxI : x ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith only [hxa],(hxz.trans hz1.le)⟩
  have hzI : z ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith only [hxa,hxz],hz1.le⟩
  let p := q j-q K
  have hEval : Y-3-2*M ≤ p.eval z-p.eval x := by
    change |(q j).eval x-f x|<1 at hxq
    change |(q j).eval z-f z|<1 at hzq
    rw [hfx] at hxq
    rw [hfz] at hzq
    dsimp [p]; simp only [eval_sub]
    have hxK := abs_le.mp (by simpa only [Real.norm_eq_abs] using hM x hxI)
    have hzK := abs_le.mp (by simpa only [Real.norm_eq_abs] using hM z hzI)
    linarith only [(abs_lt.mp hxq).2,(abs_lt.mp hzq).1,hw.2,hy.1,hxK.1,hzK.2]
  have htail : -Real.log (1-z) ≤ B*(Y+2)^2 := by
    rw [← hyz]
    have h0 : 0 ≤ y := by linarith only [hY,hy.1]
    have hy2 := pow_le_pow_left₀ (show 0 ≤ y+1 by positivity) (show y+1 ≤ Y+2 by linarith only [hy.2]) 2
    have hY2 : (1:ℝ) ≤ (Y+2)^2 := by nlinarith only [hY,sq_nonneg (Y+1)]
    have hL := le_abs_self (Real.log (Real.sqrt Real.pi))
    have hG := log_tail_upper h0
    dsimp [B]
    nlinarith only [hy2,hL,hG,mul_nonneg (abs_nonneg (Real.log (Real.sqrt Real.pi)))
      (sub_nonneg.mpr hY2)]
  have hpgrad : gradNorm p^2 ≤ 1/(16*B) := by
    have hnG : 0 ≤ gradNorm p := lpNorm_nonneg
    have heG : gradNorm p ≤ 1/(4*B) := hgrad j hj
    have h := pow_le_pow_left₀ hnG heG 2
    refine h.trans ?_
    have hS : ((1:ℝ)/(4*B))^2 = 1/(16*B^2) := by field_simp [hB0.ne']; norm_num
    rw [hS]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (by nlinarith only [mul_nonneg hB0.le (sub_nonneg.mpr hB)])
  let L := 4*B*(Y+2)
  have hYr : 0 < Y+2 := by linarith only [hY]
  have hL : 0 < L := by dsimp [L]; positivity
  have hOsc := oscillation_le p hxa hxz hz1 hL
  have hUpper : L/2*gradNorm p^2+(-Real.log (1-z))/L ≤ 3*(Y+2)/8 := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hpgrad (by positivity : 0 ≤ L/2))
      (div_le_div_of_nonneg_right htail hL.le)).trans_eq ?_
    dsimp [L]
    field_simp [hB0.ne',hYr.ne']
    ring
  have H := hEval.trans (hOsc.trans hUpper)
  dsimp [Y] at H
  linarith only [H,hM0]

/-- A power decay faster than `1/n` is incompatible with the endpoint growth. -/
private theorem no_superlinear (f : ℝ→ℝ) (hf : MemLp f 2 unitMeasure)
    (hinv : ∀ y : ℝ, 0 ≤ y → f (gaussianCDF y)=y) :
    ¬ ∃ (C ε : ℝ) (q : ℕ→ℝ[X]), 0 ≤ C ∧ 0 < ε ∧
      (∀ n, (q n).natDegree ≤ n) ∧
      ∀ n : ℕ, 0 < n → lpNorm ((q n).eval-f) 2 unitMeasure ≤ C*(n:ℝ)^(-1-ε) := by
  rintro ⟨C,ε,q,hC,hε,hd,he⟩
  let r : ℝ := (2:ℝ)^(-ε)
  have hr : 0 ≤ r := Real.rpow_nonneg (by norm_num) _
  have hr1 : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hε)
  apply no_dyadic_superlinear f hf hinv (fun j => q (2^j)) (fun j => hd _) hC hr hr1
  intro j
  refine (he (2^j) (by positivity)).trans_eq ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ)≤2),mul_comm (j:ℝ),
    Real.rpow_mul_natCast (by norm_num : (0:ℝ)≤2)]
  have h : (2:ℝ)^(-1-ε)=r/2 := by
    rw [sub_eq_add_neg,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_neg_one]
    dsimp [r]
    rw [div_eq_mul_inv,mul_comm]
  rw [h]

/-- The inverse error function on the normalized unit interval. -/
noncomputable def quantile : ℝ→ℝ := Function.invFun gaussianCDF

private theorem quantile_at (y : ℝ) : quantile (gaussianCDF y)=y :=
  Function.leftInverse_invFun cdf_mono.injective y


private theorem erfinv_no_eventual_superlinear :
    ¬ ∃ (C ε : ℝ) (N : ℕ) (q : ℕ→ℝ[X]), 0 ≤ C ∧ 0 < ε ∧
      (∀ n, (q n).natDegree ≤ n) ∧
      ∀ n : ℕ, N ≤ n → 0 < n → MemLp ((q n).eval-quantile) 2 unitMeasure ∧
        lpNorm ((q n).eval-quantile) 2 unitMeasure ≤ C*(n:ℝ)^(-1-ε) := by
  rintro ⟨C,ε,N,q,hC,hε,hd,he⟩
  let M := N+1
  have hM : 0 < M := by dsimp [M]; omega
  have hm := he M (Nat.le_succ N) hM
  have hf : MemLp quantile 2 unitMeasure := by
    have H := (continuous_memLp_unit (q M).continuous).sub hm.1
    convert H using 1
    funext x
    simp only [Pi.sub_apply]
    ring
  let p : ℕ→ℝ[X] := fun n => if n < M then 0 else q n
  let R := lpNorm quantile 2 unitMeasure
  let C' := C+R*(M:ℝ)^(1+ε)
  have hR : 0 ≤ R := lpNorm_nonneg
  have hC' : C ≤ C' := le_add_of_nonneg_right (by positivity)
  apply no_superlinear quantile hf (fun y _ => quantile_at y)
  refine ⟨C',ε,p,hC.trans hC',hε,?_,?_⟩
  · intro n
    unfold p
    split
    · simp
    · exact hd n
  · intro n hn
    unfold p
    by_cases h : n < M
    · rw [if_pos h]
      have hnR : (0:ℝ) < n := by exact_mod_cast hn
      have hmR : (n:ℝ) ≤ M := by exact_mod_cast h.le
      have hpow : (n:ℝ)^(1+ε) ≤ (M:ℝ)^(1+ε) := Real.rpow_le_rpow hnR.le hmR (by linarith)
      have hpos : (0:ℝ) < (n:ℝ)^(1+ε) := Real.rpow_pos_of_pos hnR _
      have hC'' : R*(M:ℝ)^(1+ε) ≤ C' := by dsimp [C']; linarith only [hC]
      have hval : lpNorm (fun x : ℝ => -(quantile x)) 2 unitMeasure = R := by
        simp [R]
      have hz : (fun x : ℝ => (0 : ℝ[X]).eval x) - quantile =
          fun x : ℝ => -(quantile x) := by
        funext x
        simp [Pi.sub_apply]
      rw [hz,hval]
      rw [show (-1-ε) = -(1+ε) by ring,Real.rpow_neg hnR.le,← div_eq_mul_inv]
      exact (le_div_iff₀ hpos).mpr ((mul_le_mul_of_nonneg_left hpow hR).trans hC'')
    · rw [if_neg h]
      have hle : N ≤ n := by dsimp [M] at h; omega
      exact (he n hle hn).2.trans (mul_le_mul_of_nonneg_right hC' (by positivity))

end LegendreApproximation

open Polynomial Finset MeasureTheory
open OMA.S_mo_351929

private theorem partialSum_natDegree (n : ℕ) : (partialSum n).natDegree ≤ n := by
  unfold partialSum
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  apply le_trans (Polynomial.natDegree_C_mul_le _ _)
  exact (LegendreApproximation.poly_degree i).le.trans hin

theorem OMA.solution : type_of% @OMA.S_mo_351929.main := by
  intro h
  obtain ⟨C,N,hC,h⟩ := h 2 le_rfl
  apply LegendreApproximation.erfinv_no_eventual_superlinear
  refine ⟨C,2/25,N,partialSum,hC,by norm_num,partialSum_natDegree,?_⟩
  intro n hn hpos
  have H := h n hn hpos
  norm_num at H ⊢
  exact H
