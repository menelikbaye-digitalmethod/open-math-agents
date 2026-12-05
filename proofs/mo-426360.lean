import OMAStatements.S_mo_426360
import Mathlib

open MeasureTheory Set Filter Polynomial
open scoped Topology Interval

namespace OMA.S_mo_426360

private theorem radialDerivative_step (n : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (radialDerivative n) (radialDerivative (n+1) y) y := by
  let s : ℂ := (Real.sqrt y : ℂ)
  have hs : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hy).ne'
  have hroot := (Real.hasDerivAt_sqrt hy.ne').ofReal_comp
  have he := (hroot.const_mul Complex.I).cexp
  have hp := ((radialNumerator n).hasDerivAt s).scomp y hroot
  have hpow := (hroot.inv hs).pow (2*n+1)
  have H := (he.mul hp).mul hpow
  change HasDerivAt (radialDerivative n) _ y at H
  convert H using 1
  simp only [radialDerivative, radialNumerator, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X, phase, s, smul_eq_mul,
    Pi.inv_apply, Pi.pow_apply, Pi.mul_apply, Function.comp_apply, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_ofNat, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.add_sub_cancel]
  rw [show 2*(n+1)+1 = (2*n)+3 by omega, pow_add, pow_succ _ (2*n)]
  field_simp [hs]
  ring

private theorem radialDerivative_iterated (n : ℕ) {y : ℝ} (hy : 0 < y) :
    iteratedDeriv n (radialDerivative 0) y = radialDerivative n y := by
  induction n generalizing y with
  | zero => simp [iteratedDeriv_zero]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have he : iteratedDeriv n (radialDerivative 0) =ᶠ[𝓝 y] radialDerivative n := by
      filter_upwards [Ioi_mem_nhds hy] with x hx using ih hx
    rw [he.deriv_eq, (radialDerivative_step n hy).deriv]

private theorem expPrimitiveAux_identity {n : ℕ} (P : Polynomial ℂ)
    (hP : Polynomial.derivative^[n] P = 0) :
    (expPrimitiveAux n P).derivative + C Complex.I * expPrimitiveAux n P = P := by
  induction n generalizing P with
  | zero => simpa [expPrimitiveAux] using hP.symm
  | succ n ih =>
    have h := ih P.derivative (by simpa only [Function.iterate_succ_apply] using hP)
    simp only [expPrimitiveAux, derivative_add, derivative_C_mul]
    have hI : (C Complex.I * C (-Complex.I) : Polynomial ℂ) = 1 := by
      rw [← map_mul, mul_neg, Complex.I_mul_I, neg_neg, map_one]
    calc
      _ = C (-Complex.I)*P.derivative + (C Complex.I*C (-Complex.I))*P +
          C Complex.I*((expPrimitiveAux n P.derivative).derivative +
            C Complex.I*expPrimitiveAux n P.derivative) := by ring
      _ = P := by rw [h, hI, one_mul, C_neg]; ring

private theorem expPrimitive_identity (P : Polynomial ℂ) :
    (expPrimitive P).derivative + C Complex.I*expPrimitive P = P :=
  expPrimitiveAux_identity P (iterate_derivative_eq_zero (Nat.lt_succ_self _))

private theorem phase_derivative (s : ℝ) :
    HasDerivAt phase (phase s*Complex.I) s := by
  have H := ((hasDerivAt_id s).ofReal_comp.const_mul Complex.I).cexp
  change HasDerivAt phase _ s at H
  simpa only [phase, id_eq, Complex.ofReal_one, mul_one] using H

private theorem expPrimitive_derivative (P : Polynomial ℂ) (s : ℝ) :
    HasDerivAt (fun x => phase x*(expPrimitive P).eval (x : ℂ))
      (phase s*P.eval (s : ℂ)) s := by
  have Hp := ((expPrimitive P).hasDerivAt (s : ℂ)).comp_ofReal
  have H := (phase_derivative s).mul Hp
  change HasDerivAt (fun x : ℝ => phase x*(expPrimitive P).eval (x : ℂ)) _ s at H
  have h := congrArg (Polynomial.eval (s : ℂ)) (expPrimitive_identity P)
  simp only [eval_add, eval_mul, eval_C] at h
  convert H using 1
  rw [← h]
  ring


private theorem square_image_interval {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    (fun s : ℝ => s^2) '' Ioo l u = Ioo (l^2) (u^2) := by
  ext x
  constructor
  · rintro ⟨s, ⟨hs, hs'⟩, rfl⟩
    exact ⟨pow_lt_pow_left₀ hs hl.le (by norm_num),
      pow_lt_pow_left₀ hs' (hl.le.trans hs.le) (by norm_num)⟩
  · intro hx
    have hx0 : 0 ≤ x := (sq_nonneg l).trans hx.1.le
    exact ⟨Real.sqrt x, ⟨(Real.lt_sqrt hl.le).2 hx.1,
      (Real.sqrt_lt' (hl.trans hlu)).2 hx.2⟩, Real.sq_sqrt hx0⟩

private theorem integral_base (P : Polynomial ℂ) {l u : ℝ} (hl : 0 < l) (hlu : l < u) :
    (∫ y in l^2..u^2, P.eval (y : ℂ)*radialDerivative 0 y) = evaluateRadial 0 P l u := by
  let Q := P.comp (X^2)
  have hsq : l^2 ≤ u^2 := pow_le_pow_left₀ hl.le hlu.le 2
  have hd (s : ℝ) (_ : s ∈ Ioo l u) :=
    (show HasDerivAt (fun z : ℝ => z^2) (2*s) s by
      simpa using hasDerivAt_pow 2 s).hasDerivWithinAt (s := Ioo l u)
  have hInj : InjOn (fun s : ℝ => s^2) (Ioo l u) := by
    intro x hx y hy he
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by
      have hx' := hx.1; have hy' := hy.1
      linarith)
  have hC := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hd hInj
    (fun y : ℝ => P.eval (y : ℂ)*radialDerivative 0 y)
  rw [square_image_interval hl hlu] at hC
  have he (s : ℝ) (hs : s ∈ Ioo l u) :
      |2*s| • (P.eval ((s^2 : ℝ) : ℂ)*radialDerivative 0 (s^2)) =
        (-2*Complex.I)*(phase s*Q.eval (s : ℂ)) := by
    have hpos : 0 < s := hl.trans hs.1
    have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    rw [abs_of_nonneg (by positivity), Complex.real_smul, radialDerivative, Real.sqrt_sq hpos.le,
      radialNumerator, Polynomial.eval_C]
    simp only [Nat.mul_zero, zero_add, pow_one, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Q, Polynomial.eval_comp, Polynomial.eval_pow, Polynomial.eval_X]
    field_simp [hs0]
  rw [intervalIntegral.integral_of_le hsq, integral_Ioc_eq_integral_Ioo, hC,
    setIntegral_congr_fun measurableSet_Ioo he, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hlu.le]
  have hi : IntervalIntegrable (fun s : ℝ => phase s*Q.eval (s : ℂ)) volume l u :=
    (show Continuous (fun s : ℝ => phase s*Q.eval (s : ℂ)) by
      unfold phase
      fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => expPrimitive_derivative Q s) hi]
  rfl

private theorem integral_evaluateRadial (n : ℕ) (P : Polynomial ℂ) {l u : ℝ}
    (hl : 0 < l) (hlu : l < u) :
    (∫ y in l^2..u^2, P.eval (y : ℂ)*radialDerivative n y) = evaluateRadial n P l u := by
  induction n generalizing P with
  | zero => exact integral_base P hl hlu
  | succ n ih =>
    have hsq : l^2 ≤ u^2 := pow_le_pow_left₀ hl.le hlu.le 2
    have hpos (y : ℝ) (hy : y ∈ Icc (l^2) (u^2)) : 0 < y :=
      (pow_pos hl 2).trans_le hy.1
    have hP (p : Polynomial ℂ) : Continuous (fun y : ℝ => p.eval (y : ℂ)) :=
      p.continuous.comp Complex.continuous_ofReal
    have hR (k : ℕ) : ContinuousOn (radialDerivative k) (Icc (l^2) (u^2)) :=
      fun x hx => (radialDerivative_step k (hpos x hx)).continuousAt.continuousWithinAt
    have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (u := fun y : ℝ => P.eval (y : ℂ)) (v := radialDerivative n)
      (u' := fun y : ℝ => P.derivative.eval (y : ℂ)) (v' := radialDerivative (n+1))
      (by rw [uIcc_of_le hsq]; exact (hP P).continuousOn)
      (by rw [uIcc_of_le hsq]; exact hR n)
      (fun x _ => (P.hasDerivAt (x : ℂ)).comp_ofReal)
      (fun x hx => by
        rw [min_eq_left hsq, max_eq_right hsq] at hx
        exact radialDerivative_step n (hpos x (Ioo_subset_Icc_self hx)))
      (hP P.derivative |>.intervalIntegrable _ _)
      ((hR (n+1)).intervalIntegrable_of_Icc hsq)
    rw [H, ih P.derivative, evaluateRadial]
    push_cast
    rfl


private theorem axisLift_eval (n m : ℕ) (P : Polynomial ℂ) {s : ℂ} (hs : s ≠ 0) :
    (axisLift n m P).eval (s^2) =
      s^(n-m)*(legendreDerivative n m).eval (P.eval (s^2)/s) := by
  simp only [axisLift, legendreDerivative, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hp : s^(n-m) = s^(2*j)*s^(n-m-2*j) := by
    rw [← pow_add, Nat.add_sub_of_le (by omega : 2*j ≤ n-m)]
  rw [hp, div_pow, pow_mul s 2 j]
  field_simp [pow_ne_zero (n-m-2*j) hs]

private theorem transverse_eval {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (t : ℝ) :
    (transversePoly a b).eval (argSq a b t : ℂ) = (t : ℂ) := by
  simp only [transversePoly, argSq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr ha, Complex.ofReal_ne_zero.mpr hb]
  ring

private theorem axial_eval {a b : ℝ} (hb : b ≠ 0) (t : ℝ) :
    (axialPoly a b).eval (argSq a b t : ℂ) = (a*t+b : ℝ) := by
  simp only [axialPoly, argSq, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hb]
  ring

private theorem argSq_bounds {a b t : ℝ} (ha : 0 < a) (hab : a < b)
    (ht : t ∈ Icc (-1 : ℝ) 1) : (b-a)^2 ≤ argSq a b t ∧ argSq a b t ≤ (b+a)^2 := by
  have hb := ha.trans hab
  have hc : 0 ≤ 2*a*b := by positivity
  have H := mul_le_mul_of_nonneg_left ht.1 hc
  have H' := mul_le_mul_of_nonneg_left ht.2 hc
  unfold argSq
  constructor <;> nlinarith

private theorem hankel_poly_transform (n l m : ℕ) (hm : m ≤ n) {a b t : ℝ}
    (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc (-1 : ℝ) 1) :
    hankelIntegrand n l m a b t =
      ((-2 : ℂ)^n*(a : ℂ)^m) * ((angularPoly n l m a b).eval (argSq a b t : ℂ) *
        radialDerivative n (argSq a b t)) := by
  let s := Real.sqrt (argSq a b t)
  let x := (a*t+b)/s
  have hb := ha.trans hab
  have hy : 0 < argSq a b t :=
    (pow_pos (sub_pos.mpr hab) 2).trans_le (argSq_bounds ha hab ht).1
  have hs : 0 < s := Real.sqrt_pos.2 hy
  have hss : s^2 = argSq a b t := Real.sq_sqrt hy.le
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hB : 0 ≤ 1-t^2 := by
    have H := ht.1; have H' := ht.2
    nlinarith [mul_nonneg (sub_nonneg.mpr H') (show 0 ≤ 1+t by linarith)]
  have hsx : s^2*x^2 = (a*t+b)^2 := by
    unfold x
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
  have hgeom : s^2*(1-x^2) = a^2*(1-t^2) := by
    rw [mul_sub, mul_one, hsx, hss, argSq]
    ring
  have hroot : s*Real.sqrt (1-x^2) = a*Real.sqrt (1-t^2) := by
    calc
      _ = Real.sqrt (s^2*(1-x^2)) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hs.le]
      _ = _ := by rw [hgeom, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
  let p := (Real.sqrt (1-x^2) : ℂ)
  let q := (Real.sqrt (1-t^2) : ℂ)
  have hr : (s : ℂ)^m*p^m = (a : ℂ)^m*q^m := by
    have H := congrArg (fun z : ℝ => ((z:ℂ)^m)) hroot
    simpa only [Complex.ofReal_mul, mul_pow, p, q] using H
  have hq : q^m*q^m = (1-(t:ℂ)^2)^m := by
    rw [← mul_pow, ← pow_two]
    have H := congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt hB)
    push_cast at H
    exact congrArg (fun r : ℂ => r^m) H
  have H := axisLift_eval n m (axialPoly a b) hsc
  rw [← Complex.ofReal_pow, hss, axial_eval hb.ne'] at H
  have hLift :
      (axisLift n m (axialPoly a b)).eval (argSq a b t : ℂ) =
        (s:ℂ)^(n-m)*(legendreDerivative n m).eval (x:ℂ) := by
    simpa only [x, Complex.ofReal_div] using H
  have hW : (angularPoly n l m a b).eval (argSq a b t : ℂ) =
      (1-(t:ℂ)^2)^m * ((s:ℂ)^(n-m)*(legendreDerivative n m).eval (x:ℂ)) *
        (legendreDerivative l m).eval (t:ℂ) := by
    simp only [angularPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_one, Polynomial.eval_comp, transverse_eval ha.ne' hb.ne', hLift]
  have he : (s:ℂ)^n = (s:ℂ)^m*(s:ℂ)^(n-m) := by
    rw [← pow_add, Nat.add_sub_of_le hm]
  have hsign : (-1:ℂ)^m*(-1:ℂ)^m = 1 := by rw [← mul_pow]; simp
  have hprod :
      (s:ℂ)^n * (associatedLegendre n m x * associatedLegendre l m t) =
        (a:ℂ)^m * (angularPoly n l m a b).eval (argSq a b t : ℂ) := by
    rw [he, associatedLegendre, associatedLegendre, hW]
    calc
      _ = ((-1:ℂ)^m*(-1:ℂ)^m) * ((s:ℂ)^m*p^m) * q^m *
          ((s:ℂ)^(n-m)*(legendreDerivative n m).eval (x:ℂ)) * (legendreDerivative l m).eval (t:ℂ) := by
        dsimp [p,q]; ring
      _ = _ := by rw [hsign, hr, one_mul, mul_assoc ((a:ℂ)^m), hq]; ring
  change (-2*(s:ℂ))^n*iteratedDeriv n (radialDerivative 0) (s^2) *
    associatedLegendre n m x * associatedLegendre l m t = _
  rw [radialDerivative_iterated n (pow_pos hs 2), hss, mul_pow]
  linear_combination (-2:ℂ)^n*radialDerivative n (argSq a b t) * hprod


private theorem affine_radial_integral (n : ℕ) (P : Polynomial ℂ) {a b : ℝ}
    (ha : 0 < a) (hab : a < b) :
    (∫ t in (-1:ℝ)..1, P.eval (argSq a b t : ℂ)*radialDerivative n (argSq a b t)) =
      (2*(a:ℂ)*(b:ℂ))⁻¹ * evaluateRadial n P (b-a) (b+a) := by
  let f (z : ℝ) := P.eval (z:ℂ)*radialDerivative n z
  have hb : 0 < b := ha.trans hab
  have h : (2*a*b : ℝ) ≠ 0 := by positivity
  have H := intervalIntegral.integral_comp_mul_add f (a := (-1 : ℝ)) (b := 1) h (a^2+b^2)
  rw [show 2*a*b*(-1)+(a^2+b^2) = (b-a)^2 by ring,
      show 2*a*b*1+(a^2+b^2) = (b+a)^2 by ring] at H
  simp only [f] at H
  rw [integral_evaluateRadial n P (sub_pos.mpr hab) (by linarith)] at H
  change (∫ t in (-1:ℝ)..1, f (argSq a b t)) = _
  simpa only [argSq, add_comm (a^2+b^2), Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul,
    Complex.ofReal_ofNat] using H

end OMA.S_mo_426360

open OMA.S_mo_426360 in
theorem OMA.solution : type_of% @OMA.S_mo_426360.main := by
  intro n l m a b hm ha hab
  have hz : (-1 : ℝ) ≤ 1 := by norm_num
  have hM : m ≤ n := hm.trans (min_le_left _ _)
  let P := angularPoly n l m a b
  let fac := (-2:ℂ)^n*(a:ℂ)^m
  let G (t : ℝ) := fac * (P.eval (argSq a b t : ℂ)*radialDerivative n (argSq a b t))
  have hg (t : ℝ) (ht : t ∈ Icc (-1:ℝ) 1) :
      hankelIntegrand n l m a b t = G t :=
    hankel_poly_transform n l m hM ha hab ht
  have hcont : ContinuousOn G (Icc (-1 : ℝ) 1) := by
    intro t ht
    have hc : Continuous (argSq a b) := by unfold argSq; fun_prop
    have hp : Continuous (fun t : ℝ => P.eval (argSq a b t : ℂ)) :=
      P.continuous.comp (Complex.continuous_ofReal.comp hc)
    have hpos : 0 < argSq a b t :=
      (pow_pos (sub_pos.mpr hab) 2).trans_le (argSq_bounds ha hab ht).1
    have hr : ContinuousAt (fun x => radialDerivative n (argSq a b x)) t :=
      (radialDerivative_step n hpos).continuousAt.comp hc.continuousAt
    exact (continuousAt_const.mul (hp.continuousAt.mul hr)).continuousWithinAt
  constructor
  · exact (hcont.congr (fun t ht => hg t ht)).intervalIntegrable_of_Icc hz
  · unfold hankelIntegral
    calc
      _ = ∫ t in (-1:ℝ)..1, G t := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hz]
        exact hg
      _ = _ := by
        unfold G
        rw [intervalIntegral.integral_const_mul, affine_radial_integral n P ha hab]
        unfold elementaryValue fac P
        ring
