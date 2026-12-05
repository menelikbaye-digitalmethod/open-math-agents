import OMAStatements.S_oeis_a355585
import Mathlib

/-!
# Resistances along an axis of the infinite triangular lattice (OEIS A355585)

With z = e^(-x + i y) the integrand of R(n,0) is the sum over m < n of Re (z^m (1 - z)) / (sinh x cos y). On the curve
M^2 = -(z^2 - 14 z + 1) one has z' = -(1 - z) M / (2 sinh x cos y), so d/dy (2 z^(n+1) M) has real part the Legendre
combination (n+2) K(n+2) - 7 (2n+3) K(n+1) + (n+1) K(n) of the integrands. Integrating gives the recurrence of P_n(7) with
right-hand side -4 sqrt 3, and the first integral, pi/3, is an argument of 7 - z - i M.

H. Pfoertner conjectured the pattern. A written proof was posted by oniondas
(github.com/oniondas/electronics-oeis-conjectures, proofs/lattice-and-resistors.md) on 28 Nov 2026.
-/

noncomputable section
open Real Set Filter Topology MeasureTheory

namespace Tri

def w (y : ℝ) : ℝ := √(4 - cos y ^ 2)
def T (y : ℝ) : ℝ := 1 + sin y ^ 2 + sin y * w y
/-- `z = e^(-x + i y)` in rational form. -/
def z (y : ℝ) : ℂ := cos y * (cos y + sin y * Complex.I) / T y
def eta (y : ℝ) : ℂ := w y - sin y - Complex.I * cos y / T y
def M (y : ℝ) : ℂ := 2 * (cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y) / (T y * eta y)

lemma wsq (y : ℝ) : w y ^ 2 = 4 - cos y ^ 2 := sq_sqrt (by nlinarith [cos_sq_le_one y])
lemma w_pos (y : ℝ) : 0 < w y := sqrt_pos.2 (by nlinarith [cos_sq_le_one y])
lemma w_ge (y : ℝ) : √3 ≤ w y := sqrt_le_sqrt (by nlinarith [cos_sq_le_one y])
lemma w_gt (y : ℝ) : (1.7 : ℝ) < w y := by
  rw [w, lt_sqrt (by norm_num)]; nlinarith [cos_sq_le_one y]

abbrev D : Set ℝ := Icc 0 (π / 2)
lemma s0 {y : ℝ} (h : y ∈ D) : 0 ≤ sin y := sin_nonneg_of_nonneg_of_le_pi h.1 (by linarith [h.2, pi_pos])
lemma c0 {y : ℝ} (h : y ∈ D) : 0 ≤ cos y := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [h.1, pi_pos]) h.2
lemma T1 {y : ℝ} (h : y ∈ D) : 1 ≤ T y := by
  have := mul_nonneg (s0 h) (w_pos y).le
  rw [T]; nlinarith [sq_nonneg (sin y)]
lemma Tne {y : ℝ} (h : y ∈ D) : (T y : ℂ) ≠ 0 := by
  have := T1 h
  exact_mod_cast (by linarith : T y ≠ 0) 

lemma hs (y : ℝ) : (sin y : ℂ) ^ 2 = 1 - (cos y : ℂ) ^ 2 := by
  have := sin_sq y; exact_mod_cast this
lemma hw (y : ℝ) : (w y : ℂ) ^ 2 = 4 - (cos y : ℂ) ^ 2 := by exact_mod_cast wsq y
lemma hT (y : ℝ) : (T y : ℂ) = 1 + (sin y : ℂ) ^ 2 + sin y * w y := by rw [T]; push_cast; ring

lemma eta_re (y : ℝ) : (eta y).re = w y - sin y := by
  have : eta y = ((w y - sin y : ℝ) : ℂ) - ((cos y / T y : ℝ) : ℂ) * Complex.I := by
    rw [eta]; push_cast; ring
  rw [this, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero]

lemma eta_ne {y : ℝ} : eta y ≠ 0 := by
  intro e
  have := congrArg Complex.re e
  rw [eta_re, Complex.zero_re] at this
  linarith [w_gt y, sin_le_one y]

lemma one_sub {y : ℝ} (h : y ∈ D) : 1 - z y = sin y * eta y := by
  have t := Tne h
  have a := hs y; have b := hw y; have c := hT y
  have i := Complex.I_sq
  rw [z, eta]
  field_simp
  rw [c]
  grind

lemma M_sq {y : ℝ} (h : y ∈ D) : M y ^ 2 = -(z y ^ 2 - 14 * z y + 1) := by
  have t := Tne h
  have e := eta_ne (y := y)
  have a := hs y; have b := hw y; have c := hT y
  have i := Complex.I_sq
  have key : 4 * (cos y + sin y * Complex.I : ℂ) ^ 2 * (2 + cos y ^ 2 - Complex.I * w y * cos y) ^ 2 * T y ^ 2 =
      -((cos y * (cos y + sin y * Complex.I)) ^ 2 - 14 * (cos y * (cos y + sin y * Complex.I)) * T y + T y ^ 2) *
        (T y * (w y - sin y) - Complex.I * cos y) ^ 2 := by
    rw [c]
    generalize (cos y : ℂ) = C at *
    generalize (sin y : ℂ) = S at *
    generalize (w y : ℂ) = W at *
    generalize Complex.I = J at *
    clear c e t
    grind
  have e2 : (T y : ℂ) * eta y = T y * (w y - sin y) - Complex.I * cos y := by
    rw [eta]; field_simp
  have e3 : (T y : ℂ) * eta y ≠ 0 := mul_ne_zero t e
  have hz : z y * T y = cos y * (cos y + sin y * Complex.I) := by rw [z]; field_simp
  have hM : M y * (T y * eta y) = 2 * (cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y) := by
    rw [M, div_mul_cancel₀ _ e3]
  rw [← e2] at key
  refine mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 2 t) (pow_ne_zero 2 e3)) ?_
  generalize (T y : ℂ) * eta y = X at *
  linear_combination (M y * X + 2 * (cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y)) * T y ^ 2 * hM + key
    + X ^ 2 * (z y * T y + cos y * (cos y + sin y * Complex.I) - 14 * T y) * hz

lemma w_deriv (y : ℝ) : HasDerivAt w (cos y * sin y / w y) y := by
  have h : HasDerivAt (fun y => 4 - cos y ^ 2) (2 * cos y * sin y) y := by
    refine (((hasDerivAt_cos y).fun_pow 2).const_sub 4).congr_deriv ?_
    push_cast; ring
  refine (h.sqrt (by nlinarith [cos_sq_le_one y])).congr_deriv ?_
  rw [w]
  ring

lemma T_deriv (y : ℝ) : HasDerivAt T (2 * sin y * cos y + (cos y * w y + sin y * (cos y * sin y / w y))) y := by
  refine ((((hasDerivAt_sin y).fun_pow 2).const_add 1).fun_add ((hasDerivAt_sin y).fun_mul (w_deriv y))).congr_deriv ?_
  push_cast; ring

lemma z_deriv {y : ℝ} (h : y ∈ D) : HasDerivAt z (-(M y * eta y / (2 * w y))) y := by
  have t := Tne h
  have e := eta_ne (y := y)
  have wn : (w y : ℂ) ≠ 0 := by exact_mod_cast (w_pos y).ne'
  have dc := (hasDerivAt_cos y).ofReal_comp
  have ds := (hasDerivAt_sin y).ofReal_comp
  have dT := (T_deriv y).ofReal_comp
  refine ((dc.fun_mul (dc.fun_add (ds.mul_const Complex.I))).fun_div dT t).congr_deriv ?_
  have a := hs y; have b := hw y; have c := hT y
  have i := Complex.I_sq
  have key : ((-sin y * (cos y + sin y * Complex.I) + cos y * (-sin y + cos y * Complex.I)) * T y * w y -
      cos y * (cos y + sin y * Complex.I) * (2 * sin y * cos y * w y + (cos y * w y * w y + sin y * (cos y * sin y))) : ℂ) =
      -((cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y)) * T y := by
    rw [c]
    generalize (cos y : ℂ) = C at *
    generalize (sin y : ℂ) = S at *
    generalize (w y : ℂ) = W at *
    generalize Complex.I = J at *
    clear c e t
    grind
  have hM : M y * eta y = 2 * (cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y) / T y := by
    rw [M]; field_simp
  rw [hM]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat]
  rw [div_eq_iff (pow_ne_zero 2 t)]
  refine mul_right_cancel₀ wn ?_
  have hr : (cos y * sin y / w y : ℂ) * w y = cos y * sin y := div_mul_cancel₀ _ wn
  have hq : 2 * (cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y) / T y / (2 * w y) * (T y ^ 2 * w y) =
      (cos y + sin y * Complex.I) * (2 + cos y ^ 2 - Complex.I * w y * cos y) * T y := by
    field_simp
  linear_combination key - (cos y * (cos y + sin y * Complex.I)) * sin y * hr + hq

end Tri
end

noncomputable section
open Real Set Filter Topology MeasureTheory

namespace Tri

lemma M_ne {y : ℝ} (h : y ∈ D) : M y ≠ 0 := by
  have t := Tne h
  have e := eta_ne (y := y)
  have n1 : (cos y + sin y * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have r := congrArg Complex.re h0
    have i := congrArg Complex.im h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero, Complex.zero_re,
      Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add, Complex.zero_im] at r i
    have := sin_sq_add_cos_sq y
    rw [r, i] at this
    norm_num at this
  have n2 : (2 + cos y ^ 2 - Complex.I * w y * cos y : ℂ) ≠ 0 := by
    intro h0
    have e : (2 + cos y ^ 2 - Complex.I * w y * cos y : ℂ) = ((2 + cos y ^ 2 : ℝ) : ℂ) - ((w y * cos y : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat]; ring
    have r := congrArg Complex.re h0
    rw [e, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, sub_zero, Complex.zero_re] at r
    nlinarith [sq_nonneg (cos y)]
  rw [M]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero n1) n2) (mul_ne_zero t e)

lemma w_cont : Continuous w := by unfold w; fun_prop
lemma T_cont : Continuous T := by unfold T; have := w_cont; fun_prop
lemma cw : Continuous fun y => (w y : ℂ) := Complex.continuous_ofReal.comp w_cont
lemma cT : Continuous fun y => (T y : ℂ) := Complex.continuous_ofReal.comp T_cont
lemma cc : Continuous fun y : ℝ => (cos y : ℂ) := Complex.continuous_ofReal.comp continuous_cos
lemma cs : Continuous fun y : ℝ => (sin y : ℂ) := Complex.continuous_ofReal.comp continuous_sin

lemma z_cont : ContinuousOn z D :=
  (cc.mul (cc.add (cs.mul continuous_const))).continuousOn.div cT.continuousOn fun _ h => Tne h
lemma eta_cont : ContinuousOn eta D :=
  (cw.sub cs).continuousOn.sub ((continuous_const.mul cc).continuousOn.div cT.continuousOn fun _ h => Tne h)
lemma M_cont : ContinuousOn M D :=
  (((continuous_const.mul (cc.add (cs.mul continuous_const))).mul
    ((continuous_const.add (cc.pow 2)).sub ((continuous_const.mul cw).mul cc))).continuousOn).div
    (cT.continuousOn.mul eta_cont) fun _ h => mul_ne_zero (Tne h) eta_ne

lemma M_diff {y : ℝ} (h : y ∈ D) : DifferentiableAt ℝ M y := by
  have t := Tne h
  have dc := (hasDerivAt_cos y).ofReal_comp.differentiableAt
  have ds := (hasDerivAt_sin y).ofReal_comp.differentiableAt
  have dT := (T_deriv y).ofReal_comp.differentiableAt
  have dw := (w_deriv y).ofReal_comp.differentiableAt
  have de : DifferentiableAt ℝ eta y := (dw.fun_sub ds).fun_sub ((dc.const_mul Complex.I).fun_div dT t)
  exact (((dc.fun_add (ds.mul_const Complex.I)).const_mul 2).fun_mul
    (((dc.fun_pow 2).const_add 2).fun_sub ((dw.const_mul Complex.I).fun_mul dc))).fun_div (dT.fun_mul de) (mul_ne_zero t eta_ne)

lemma Ioo_D {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : y ∈ D := ⟨h.1.le, h.2.le⟩

lemma wne (y : ℝ) : (w y : ℂ) ≠ 0 := by exact_mod_cast (w_pos y).ne'

lemma M_deriv {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : HasDerivAt M ((z y - 7) * eta y / (2 * w y)) y := by
  have hD := Ioo_D h
  have hm := (M_diff hD).hasDerivAt
  have hz := z_deriv hD
  have e1 := hm.fun_pow 2
  have e2 := (((hz.fun_pow 2).fun_sub (hz.const_mul 14)).add_const 1).fun_neg
  have ev : (fun y => M y ^ 2) =ᶠ[𝓝 y] fun y => -(z y ^ 2 - 14 * z y + 1) := by
    filter_upwards [Ioo_mem_nhds h.1 h.2] with x hx using M_sq (Ioo_D hx)
  have u := e1.unique (e2.congr_of_eventuallyEq ev)
  have mn := M_ne hD
  have wn := wne y
  refine hm.congr_deriv ?_
  refine mul_left_cancel₀ (mul_ne_zero two_ne_zero mn) ?_
  norm_num at u
  rw [u]
  field_simp
  ring

/-- Integrand of the differences of resistances. -/
def K (m : ℕ) (y : ℝ) : ℝ := (z y ^ m * eta y / w y).re

lemma K_cont (m : ℕ) : ContinuousOn (K m) D :=
  Complex.continuous_re.comp_continuousOn (((z_cont.pow m).mul eta_cont).div cw.continuousOn fun y _ => wne y)

lemma K_int (m : ℕ) : IntervalIntegrable (K m) volume 0 (π / 2) :=
  ContinuousOn.intervalIntegrable (by rw [uIcc_of_le (by positivity)]; exact K_cont m)

def kap (m : ℕ) : ℝ := ∫ y in (0:ℝ)..(π / 2), K m y

lemma at0 : z 0 = 1 ∧ M 0 = 2 * (√3 : ℝ) := by
  have w0 : w 0 = √3 := by rw [w, cos_zero]; norm_num
  have t0 : T 0 = 1 := by simp [T]
  have sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have en := eta_ne (y := 0)
  rw [eta, w0, t0, sin_zero, cos_zero] at en
  constructor
  · rw [z, t0, cos_zero, sin_zero]; simp
  · rw [M, eta, w0, t0, cos_zero, sin_zero]
    simp only [Complex.ofReal_one, Complex.ofReal_zero, zero_mul, add_zero, sub_zero, mul_one, div_one, one_mul, one_pow] at en ⊢
    rw [div_eq_iff en]
    linear_combination (-2) * sq

lemma atpi : z (π / 2) = 0 ∧ M (π / 2) = Complex.I := by
  have w0 : w (π / 2) = 2 := by
    rw [w, cos_pi_div_two, show (4:ℝ) - 0 ^ 2 = 2 ^ 2 by norm_num]; exact sqrt_sq (by norm_num)
  have t0 : T (π / 2) = 4 := by rw [T, w0, sin_pi_div_two]; norm_num
  constructor
  · rw [z, cos_pi_div_two]; simp
  · rw [M, eta, w0, t0, cos_pi_div_two, sin_pi_div_two]
    norm_num
    ring

lemma F_deriv (n : ℕ) {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun y => (2 * (z y ^ (n + 1) * M y)).re)
      ((n + 2) * K (n + 2) y - 7 * (2 * n + 3) * K (n + 1) y + (n + 1) * K n y) y := by
  have hD := Ioo_D h
  have wn := wne y
  have d := (((z_deriv hD).fun_pow (n + 1)).fun_mul (M_deriv h)).const_mul 2
  have r := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y d)
  refine HasDerivAt.congr_deriv r ?_
  have e : (2 * ((↑(n + 1) * z y ^ (n + 1 - 1) * -(M y * eta y / (2 * w y))) * M y + z y ^ (n + 1) * ((z y - 7) * eta y / (2 * w y))) : ℂ) =
      ((n + 2 : ℝ) : ℂ) * (z y ^ (n + 2) * eta y / w y) - ((7 * (2 * n + 3) : ℝ) : ℂ) * (z y ^ (n + 1) * eta y / w y)
        + ((n + 1 : ℝ) : ℂ) * (z y ^ n * eta y / w y) := by
    have q := M_sq hD
    rw [Nat.add_sub_cancel, show M y * eta y / (2 * w y) = M y * (eta y / w y) / 2 by field_simp,
      show (z y - 7) * eta y / (2 * w y) = (z y - 7) * (eta y / w y) / 2 by field_simp, mul_div_assoc, mul_div_assoc, mul_div_assoc]
    push_cast
    linear_combination (-((n:ℂ) + 1)) * z y ^ n * (eta y / w y) * q
  rw [Complex.reCLM_apply, e, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  rfl

lemma rec' (n : ℕ) : (n + 2) * kap (n + 2) - 7 * (2 * n + 3) * kap (n + 1) + (n + 1) * kap n = -4 * √3 := by
  have hc : ContinuousOn (fun y => (2 * (z y ^ (n + 1) * M y)).re) D :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul ((z_cont.pow _).mul M_cont))
  have i1 := (K_int (n + 2)).const_mul (n + 2 : ℝ)
  have i2 := (K_int (n + 1)).const_mul (7 * (2 * n + 3) : ℝ)
  have i3 := (K_int n).const_mul (n + 1 : ℝ)
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hc (fun y h => F_deriv n h) ((i1.sub i2).add i3)
  rw [intervalIntegral.integral_add (i1.sub i2) i3, intervalIntegral.integral_sub i1 i2] at f
  simp only [intervalIntegral.integral_const_mul] at f
  rw [atpi.1, at0.1, at0.2] at f
  simp only [kap]
  rw [f]
  simp
  ring

lemma F0_deriv {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) :
    HasDerivAt (fun y => (2 * M y).re) (K 1 y - 7 * K 0 y) y := by
  have wn := wne y
  have r := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((M_deriv h).const_mul 2))
  refine HasDerivAt.congr_deriv r ?_
  have e : (2 * ((z y - 7) * eta y / (2 * w y)) : ℂ) = z y ^ 1 * eta y / w y - ((7 : ℝ) : ℂ) * (z y ^ 0 * eta y / w y) := by
    push_cast; field_simp
  rw [Complex.reCLM_apply, e, Complex.sub_re, Complex.re_ofReal_mul]
  rfl

lemma rec0 : kap 1 - 7 * kap 0 = -4 * √3 := by
  have hc : ContinuousOn (fun y => (2 * M y).re) D :=
    Complex.continuous_re.comp_continuousOn (continuousOn_const.mul M_cont)
  have i2 := (K_int 0).const_mul (7 : ℝ)
  have f := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hc (fun y h => F0_deriv h) ((K_int 1).sub i2)
  rw [intervalIntegral.integral_sub (K_int 1) i2] at f
  simp only [intervalIntegral.integral_const_mul] at f
  rw [atpi.2, at0.2] at f
  simp only [kap]
  rw [f]
  simp
  ring

def V (y : ℝ) : ℂ := 7 - z y - Complex.I * M y

lemma z_norm {y : ℝ} (h : y ∈ D) : ‖z y‖ ≤ 1 := by
  have t := T1 h
  have n1 : ‖(cos y + sin y * Complex.I : ℂ)‖ = 1 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I]; exact Complex.norm_exp_ofReal_mul_I y
  rw [z, norm_div, norm_mul, n1, mul_one, Complex.norm_real, Complex.norm_real, norm_eq_abs, norm_eq_abs,
    abs_of_nonneg (c0 h), abs_of_pos (by linarith), div_le_one (by linarith)]
  exact (cos_le_one y).trans t

lemma M_norm {y : ℝ} (h : y ∈ D) : ‖M y‖ ≤ 4 := by
  have z1 := z_norm h
  have : ‖M y‖ ^ 2 ≤ 4 ^ 2 := by
    rw [← norm_pow, M_sq h, norm_neg]
    calc _ ≤ ‖z y‖ ^ 2 + 14 * ‖z y‖ + 1 := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_one]
          gcongr
          refine (norm_sub_le _ _).trans ?_
          rw [norm_pow, norm_mul]; norm_num
      _ ≤ 4 ^ 2 := by nlinarith [norm_nonneg (z y)]
  exact le_of_sq_le_sq this (by norm_num)

lemma V_re {y : ℝ} (h : y ∈ D) : 0 < (V y).re := by
  have a := Complex.abs_re_le_norm (z y)
  have b := Complex.abs_re_le_norm (Complex.I * M y)
  rw [norm_mul, Complex.norm_I, one_mul] at b
  have z1 := z_norm h
  have m1 := M_norm h
  have : (V y).re = 7 - (z y).re - (Complex.I * M y).re := by simp [V]
  rw [this]
  linarith [le_abs_self (z y).re, le_abs_self (Complex.I * M y).re]

lemma V_slit {y : ℝ} (h : y ∈ D) : V y ∈ Complex.slitPlane := Or.inl (V_re h)

lemma V_deriv {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : HasDerivAt V (Complex.I * eta y / (2 * w y) * V y) y := by
  refine (((z_deriv (Ioo_D h)).const_sub 7).fun_sub ((M_deriv h).const_mul Complex.I)).congr_deriv ?_
  have wn := wne y
  have i := Complex.I_sq
  rw [V]
  field_simp
  linear_combination (M y * eta y) * i

lemma log_deriv {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : HasDerivAt (fun y => 2 * (Complex.log (V y)).im) (K 0 y) y := by
  have s := V_slit (Ioo_D h)
  have r := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y ((V_deriv h).clog_real s)).const_mul 2
  refine HasDerivAt.congr_deriv r ?_
  have vn := Complex.slitPlane_ne_zero s
  rw [mul_div_cancel_right₀ _ vn, Complex.imCLM_apply, K, pow_zero, one_mul,
    show (Complex.I * eta y / (2 * w y) : ℂ) = ((1 / 2 : ℝ) : ℂ) * (Complex.I * (eta y / w y)) by push_cast; ring,
    Complex.im_ofReal_mul, Complex.I_mul_im]
  ring

lemma kap0 : kap 0 = π / 3 := by
  have hV : ContinuousOn V D := (continuousOn_const.sub z_cont).sub (continuousOn_const.mul M_cont)
  have hc : ContinuousOn (fun y => 2 * (Complex.log (V y)).im) D :=
    continuousOn_const.mul (Complex.continuous_im.comp_continuousOn (hV.clog fun y h => V_slit h))
  rw [kap, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hc (fun y h => log_deriv h) (K_int 0)]
  have v1 : V (π / 2) = ((8 : ℝ) : ℂ) := by
    rw [V, atpi.1, atpi.2, Complex.I_mul_I]; push_cast; norm_num
  have v0 : V 0 = ((4 * √3 : ℝ) : ℂ) * (((cos (-(π / 6)) : ℝ) : ℂ) + ((sin (-(π / 6)) : ℝ) : ℂ) * Complex.I) := by
    have sq : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    rw [V, at0.1, at0.2, cos_neg, sin_neg, cos_pi_div_six, sin_pi_div_six]
    push_cast
    linear_combination (-2) * sq
  rw [v1, v0, Complex.log_im, Complex.log_im, Complex.arg_ofReal_of_nonneg (by norm_num), Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_mul_cos_add_sin_mul_I (by positivity) ⟨by linarith [pi_pos], by linarith [pi_pos]⟩]
  ring

end Tri
end

noncomputable section
open Real Set Filter Topology MeasureTheory

namespace Tri

def leg (m : ℕ) : ℤ := (-1) ^ m * ∑ k ∈ Finset.range (m + 1),
    (-4) ^ k * (Nat.choose (2 * k) k : ℤ) * (Nat.choose (m + k) (m - k) : ℤ)

/-- `C(m+k, 2k) C(2k,k)`, zero for `k > m`. -/
def cf (m k : ℕ) : ℤ := (Nat.choose (2 * k) k : ℤ) * (Nat.choose (m + k) (2 * k) : ℤ)

lemma leg_eq (m N : ℕ) (h : m < N) : leg m = (-1) ^ m * ∑ k ∈ Finset.range N, (-4) ^ k * cf m k := by
  rw [leg]
  congr 1
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (show m + 1 ≤ N by omega))]
  · refine Finset.sum_congr rfl fun k hk => ?_
    have : k ≤ m := by have := Finset.mem_range.1 hk; omega
    rw [cf, ← Nat.choose_symm_of_eq_add (show m + k = (m - k) + 2 * k by omega)]
    ring
  · intro k _ hk
    have : m < k := by have := Finset.mem_range.not.1 hk; omega
    rw [cf, Nat.choose_eq_zero_of_lt (show m + k < 2 * k by omega)]
    simp

lemma pas (N j : ℕ) : ((N + 1).choose (j + 1) : ℤ) = N.choose j + N.choose (j + 1) := by
  exact_mod_cast Nat.choose_succ_succ N j

/-- Coefficientwise Legendre recurrence. -/
lemma cf_rec (n k : ℕ) : ((n : ℤ) + 2) * cf (n + 2) (k + 1) - (2 * n + 3) * cf (n + 1) (k + 1) + (n + 1) * cf n (k + 1) =
    2 * (2 * n + 3) * cf (n + 1) k := by
  have cb : ((k : ℤ) + 1) * (Nat.choose (2 * (k + 1)) (k + 1) : ℤ) = 2 * (2 * k + 1) * (Nat.choose (2 * k) k : ℤ) := by
    have := Nat.succ_mul_centralBinom_succ k
    rw [Nat.centralBinom, Nat.centralBinom] at this
    exact_mod_cast this
  have e2 : n + 2 + (k + 1) = (n + k + 1) + 2 := by ring
  have e1 : n + 1 + (k + 1) = (n + k + 1) + 1 := by ring
  have e0 : n + (k + 1) = n + k + 1 := by ring
  have e3 : n + 1 + k = n + k + 1 := by ring
  have s2 : 2 * (k + 1) = 2 * k + 2 := by ring
  have p1 := pas (n + k + 1) (2 * k + 1)
  have p2 := pas (n + k + 2) (2 * k + 1)
  have p3 := pas (n + k + 1) (2 * k)
  have ab : ((2 * k : ℤ) + 1) * ((n + k + 1).choose (2 * k + 1) : ℤ) = ((n : ℤ) + 1 - k) * ((n + k + 1).choose (2 * k) : ℤ) := by
    rcases le_or_gt (2 * k) (n + k + 1) with h | h
    · have := Nat.choose_succ_right_eq (n + k + 1) (2 * k)
      have c : ((n + k + 1 - 2 * k : ℕ) : ℤ) = (n : ℤ) + 1 - k := by push_cast [Nat.cast_sub h]; ring
      have t : ((n + k + 1).choose (2 * k + 1) : ℤ) * ((2 * k + 1 : ℕ) : ℤ) = ((n + k + 1).choose (2 * k) : ℤ) * ((n + k + 1 - 2 * k : ℕ) : ℤ) := by
        exact_mod_cast this
      rw [c] at t
      push_cast at t
      linear_combination t
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
  simp only [cf, e2, e1, e0, e3]
  rw [s2] at *
  refine mul_left_cancel₀ (show (k : ℤ) + 1 ≠ 0 by positivity) ?_
  rw [show n + k + 1 + 2 = n + k + 2 + 1 by ring, show 2 * k + 2 = 2 * k + 1 + 1 by ring] at *
  rw [show n + k + 1 + 1 = n + k + 2 by ring] at *
  rw [p2, p1, p3]
  generalize ((n + k + 1).choose (2 * k) : ℤ) = C0 at *
  generalize ((n + k + 1).choose (2 * k + 1) : ℤ) = C1 at *
  generalize ((n + k + 1).choose (2 * k + 1 + 1) : ℤ) = C2 at *
  linear_combination (((n : ℤ) + 2) * (C0 + C1 + (C1 + C2)) - (2 * n + 3) * (C1 + C2) + (n + 1) * C2) * cb +
    2 * ((2 * k).choose k : ℤ) * ab

lemma cf_zero (n : ℕ) : cf n 0 = 1 := by simp [cf]

lemma leg_rec (n : ℕ) : ((n : ℤ) + 2) * leg (n + 2) - 7 * (2 * n + 3) * leg (n + 1) + (n + 1) * leg n = 0 := by
  rw [leg_eq (n + 2) (n + 3) (by omega), leg_eq (n + 1) (n + 2) (by omega), leg_eq n (n + 3) (by omega)]
  have h1 : ∑ k ∈ Finset.range (n + 2), (-4 : ℤ) ^ k * cf (n + 1) k = ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf (n + 1) k := by
    have a := leg_eq (n + 1) (n + 2) (by omega)
    have b := leg_eq (n + 1) (n + 3) (by omega)
    rw [a] at b
    exact mul_left_cancel₀ (pow_ne_zero _ (by norm_num)) b
  have key : ((n : ℤ) + 2) * ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf (n + 2) k
      - (2 * n + 3) * ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf (n + 1) k
      + (n + 1) * ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf n k =
      -8 * (2 * n + 3) * ∑ k ∈ Finset.range (n + 2), (-4 : ℤ) ^ k * cf (n + 1) k := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      Finset.sum_range_succ']
    rw [cf_zero, cf_zero, cf_zero]
    rw [show ((n : ℤ) + 2) * ((-4) ^ 0 * 1) - (2 * n + 3) * ((-4) ^ 0 * 1) + (n + 1) * ((-4) ^ 0 * 1) = 0 by ring, add_zero]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := cf_rec n k
    rw [pow_succ]
    linear_combination (-4) ^ k * (-4) * this
  rw [h1] at key ⊢
  rw [pow_succ, pow_succ]
  generalize ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf (n + 2) k = A at *
  generalize ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf (n + 1) k = B at *
  generalize ∑ k ∈ Finset.range (n + 3), (-4 : ℤ) ^ k * cf n k = C at *
  linear_combination (-1) ^ n * key

lemma leg0 : leg 0 = 1 := by simp [leg]
lemma leg1 : leg 1 = 7 := by norm_num [leg, Finset.sum_range_succ, Nat.choose]

/-- The rational second components: `κ m = (π/3) P_m(7) + 2 √3 v m`. -/
def v : ℕ → ℚ
  | 0 => 0
  | 1 => -2
  | n + 2 => (7 * (2 * n + 3) * v (n + 1) - (n + 1) * v n - 2) / (n + 2)

lemma v_rec (n : ℕ) : ((n : ℚ) + 2) * v (n + 2) = 7 * (2 * n + 3) * v (n + 1) - (n + 1) * v n - 2 := by
  rw [v]; field_simp

lemma kap_eq (m : ℕ) : kap m = π / 3 * leg m + 2 * √3 * (v m : ℝ) := by
  induction m using Nat.strong_induction_on with | _ m ih =>
  match m, ih with
  | 0, _ => rw [kap0, leg0, v]; simp
  | 1, _ => 
    have := rec0
    rw [kap0] at this
    rw [leg1, v]; push_cast; linarith
  | n + 2, ih =>
    have r := rec' n
    rw [ih (n + 1) (by omega), ih n (by omega)] at r
    have l : ((n : ℝ) + 2) * leg (n + 2) - 7 * (2 * n + 3) * leg (n + 1) + (n + 1) * leg n = 0 := by exact_mod_cast leg_rec n
    have q : ((n : ℝ) + 2) * (v (n + 2) : ℝ) = 7 * (2 * n + 3) * (v (n + 1) : ℝ) - (n + 1) * (v n : ℝ) - 2 := by
      exact_mod_cast v_rec n
    refine mul_left_cancel₀ (show (n : ℝ) + 2 ≠ 0 by positivity) ?_
    linear_combination r - π / 3 * l - 2 * √3 * q

end Tri
end

noncomputable section
open Real Set Filter Topology MeasureTheory

namespace Tri
open OMA.S_oeis_a355585 (R xv legendre7)

lemma cpos {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [h.1, pi_pos], h.2⟩
lemma spos {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : 0 < sin y := sin_pos_of_pos_of_lt_pi h.1 (by linarith [h.2, pi_pos])

lemma arg_ge {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : 1 ≤ 2 / cos y - cos y := by
  have c := cpos h
  rw [le_sub_iff_add_le, le_div_iff₀ c]
  nlinarith [cos_le_one y]

lemma sinh_xv {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : sinh (xv y) = sin y * w y / cos y := by
  have c := cpos h
  have s := spos h
  have wp := w_pos y
  rw [xv, sinh_arcosh (arg_ge h), show (2 / cos y - cos y) ^ 2 - 1 = (sin y * w y / cos y) ^ 2 by
    rw [div_pow, mul_pow, wsq, sin_sq]; field_simp; ring]
  exact sqrt_sq (by positivity)

lemma exp_xv {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) : exp (-xv y) = cos y / T y := by
  have c := cpos h
  have t := T1 (Ioo_D h)
  have : exp (-xv y) = cosh (xv y) - sinh (xv y) := by rw [cosh_sub_sinh]
  rw [this, sinh_xv h, xv, cosh_arcosh (arg_ge h), eq_div_iff (by linarith)]
  field_simp
  rw [T]
  have a := sin_sq y
  have b := wsq y
  grind

lemma z_pow {y : ℝ} (h : y ∈ Ioo 0 (π / 2)) (n : ℕ) : (z y ^ n).re = exp (-(n:ℝ) * xv y) * cos (n * y) := by
  have e : z y = ((exp (-xv y) : ℝ) : ℂ) * Complex.exp (y * Complex.I) := by
    rw [exp_xv h, z, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_div]
    ring
  rw [e, mul_pow, ← Complex.ofReal_pow, Complex.re_ofReal_mul, ← exp_nat_mul, ← Complex.exp_nat_mul]
  rw [show (n : ℝ) * -xv y = -(n : ℝ) * xv y by ring, show (n : ℂ) * (y * Complex.I) = ((n * y : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re]

lemma R_eq (n : ℕ) : R n 0 = 1 / π * ∑ m ∈ Finset.range n, kap m := by
  rw [R]
  congr 1
  have : ∑ m ∈ Finset.range n, kap m = ∫ y in (0:ℝ)..(π / 2), ∑ m ∈ Finset.range n, K m y :=
    (intervalIntegral.integral_finset_sum fun m _ => K_int m).symm
  rw [this]
  rw [intervalIntegral.integral_of_le (by positivity), intervalIntegral.integral_of_le (by positivity),
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun y h => ?_
  have c := cpos h
  have s := spos h
  have wp := w_pos y
  have sn : (sin y : ℂ) ≠ 0 := by exact_mod_cast s.ne'
  have wn := wne y
  simp only [Nat.cast_zero, sub_zero, add_zero, Nat.abs_cast]
  rw [← z_pow h, sinh_xv h, show sin y * w y / cos y * cos y = sin y * w y by field_simp]
  have g : (∑ m ∈ Finset.range n, z y ^ m * eta y / w y : ℂ) = ((1 - z y ^ n) / ((sin y * w y : ℝ) : ℂ)) := by
    have q := mul_neg_geom_sum (z y) n
    rw [one_sub (Ioo_D h)] at q
    rw [← q, ← Finset.sum_div, ← Finset.sum_mul]
    push_cast
    rw [Complex.ofReal_sin] at sn
    field_simp
  have r := congrArg Complex.re g
  rw [Complex.re_sum, Complex.div_ofReal_re, Complex.sub_re, Complex.one_re] at r
  exact r.symm

theorem sol : ∃ s u : ℕ → ℚ, (∀ n : ℕ, R n 0 = (s n : ℝ) + 2 * Real.sqrt 3 / Real.pi * (u n : ℝ)) ∧ s 0 = 0 ∧
    ∀ n : ℕ, 1 ≤ n → s n = s (n - 1) + (legendre7 (n - 1) : ℚ) / 3 := by
  refine ⟨fun n => ∑ m ∈ Finset.range n, (legendre7 m : ℚ) / 3, fun n => ∑ m ∈ Finset.range n, v m, fun n => ?_, by simp, fun n hn => ?_⟩
  · rw [R_eq]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [kap_eq, show leg m = legendre7 m from rfl]
    have := pi_ne_zero
    field_simp
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [Finset.sum_range_succ]

end Tri
end

theorem OMA.solution : type_of% @OMA.S_oeis_a355585.main := Tri.sol
