import OMAStatements.S_mo_209033
import Mathlib

open scoped Topology BigOperators

namespace OMA_mo_209033

private noncomputable def crit (t : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (t : ℂ) * Complex.I

private noncomputable def chi (s : ℂ) : ℂ :=
  (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
    Complex.Gamma (1 - s)

private noncomputable def gFun (s : ℂ) : ℂ :=
  ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1)

private lemma crit_re (t : ℝ) : (crit t).re = 1 / 2 := by
  simp [crit]

private lemma crit_im (t : ℝ) : (crit t).im = t := by
  simp [crit]

private lemma conj_crit (t : ℝ) : starRingEnd ℂ (crit t) = 1 - crit t := by
  apply Complex.ext
  · simp [crit]; norm_num
  · simp [crit]

private lemma conj_ofReal_cpow {a : ℝ} (ha : 0 < a) (z : ℂ) :
    starRingEnd ℂ ((a : ℂ) ^ z) = (a : ℂ) ^ (starRingEnd ℂ z) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero ha0]
  rw [← Complex.exp_conj, map_mul, ← Complex.ofReal_log ha.le, Complex.conj_ofReal]

private lemma ofReal_cpow_eq_mul_exp {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    (a : ℂ) ^ ((x : ℂ) + (y : ℂ) * Complex.I) =
      (Real.exp (x * Real.log a) : ℂ) * Complex.exp ((y * Real.log a : ℝ) * Complex.I) := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero ha0, ← Complex.ofReal_log ha.le]
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma polar_of_re_pos {x y : ℝ} (hx : 0 < x) :
    (x : ℂ) + (y : ℂ) * Complex.I =
      (‖(x : ℂ) + (y : ℂ) * Complex.I‖ : ℂ) *
        Complex.exp ((Real.arctan (y / x) : ℂ) * Complex.I) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hz_re : z.re = x := by simp [z]
  have hz_im : z.im = y := by simp [z]
  have hnorm : ‖z‖ = x * Real.sqrt (1 + (y / x) ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply, hz_re, hz_im]
    have hsq : x * x + y * y = x ^ 2 * (1 + (y / x) ^ 2) := by
      field_simp [hx.ne']
    rw [hsq, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq hx.le]
  have hpos_sqrt : 0 < Real.sqrt (1 + (y / x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [Real.cos_arctan, Real.sin_arctan, hnorm]
  apply Complex.ext
  · simp only [z, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_mul, add_zero]
    field_simp [hpos_sqrt.ne']
  · simp only [z, Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero]
    field_simp [hx.ne', hpos_sqrt.ne']
    ring

private lemma sin_pi_crit_ne_zero (t : ℝ) : Complex.sin ((Real.pi : ℂ) * crit t) ≠ 0 := by
  intro h
  rw [Complex.sin_eq_zero_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hzk : crit t = (k : ℂ) := by
    have : (Real.pi : ℂ) * crit t = (Real.pi : ℂ) * (k : ℂ) := by
      rw [mul_comm (Real.pi : ℂ) (k : ℂ)]
      exact hk
    exact mul_left_cancel₀ hpi this
  have hre := congr_arg Complex.re hzk
  simp only [crit_re, Complex.intCast_re] at hre
  have h2 : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℝ) = (1 : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  omega

private lemma norm_chi_crit (t : ℝ) : ‖chi (crit t)‖ = 1 := by
  set z := crit t
  have hconj_z : starRingEnd ℂ z = 1 - z := conj_crit t
  have hconj_chi : starRingEnd ℂ (chi z) = chi (1 - z) := by
    simp only [chi, map_mul]
    have h2 : starRingEnd ℂ ((2 : ℂ) ^ z) = (2 : ℂ) ^ (1 - z) := by
      have := conj_ofReal_cpow (by norm_num : (0 : ℝ) < 2) z
      simpa [hconj_z] using this
    have hpi : starRingEnd ℂ ((Real.pi : ℂ) ^ (z - 1)) = (Real.pi : ℂ) ^ (1 - z - 1) := by
      have := conj_ofReal_cpow Real.pi_pos (z - 1)
      simpa [map_sub, map_one, hconj_z] using this
    rw [h2, hpi, ← Complex.sin_conj, ← Complex.Gamma_conj]
    simp only [map_div₀, map_mul, map_sub, map_one, Complex.conj_ofReal, map_ofNat, hconj_z]
  have hprod : chi z * chi (1 - z) = 1 := by
    have h2 : (2 : ℂ) ^ z * (2 : ℂ) ^ (1 - z) = 2 := by
      rw [← Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0)]
      have : z + (1 - z) = 1 := by ring
      rw [this, Complex.cpow_one]
    have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi : (Real.pi : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ (1 - z - 1) = (Real.pi : ℂ)⁻¹ := by
      rw [← Complex.cpow_add _ _ hpi0]
      have : z - 1 + (1 - z - 1) = -1 := by ring
      rw [this, Complex.cpow_neg_one]
    have hsin1 : Complex.sin ((Real.pi : ℂ) * (1 - z) / 2) =
        Complex.cos ((Real.pi : ℂ) * z / 2) := by
      have : (Real.pi : ℂ) * (1 - z) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * z / 2 := by ring
      rw [this, Complex.sin_pi_div_two_sub]
    have hsin2 : 2 * Complex.sin ((Real.pi : ℂ) * z / 2) *
        Complex.cos ((Real.pi : ℂ) * z / 2) = Complex.sin ((Real.pi : ℂ) * z) := by
      have h := Complex.sin_two_mul ((Real.pi : ℂ) * z / 2)
      have harg : 2 * ((Real.pi : ℂ) * z / 2) = (Real.pi : ℂ) * z := by ring
      rw [harg] at h
      exact h.symm
    have hgam : Complex.Gamma (1 - z) * Complex.Gamma (1 - (1 - z)) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z) := by
      have : 1 - (1 - z) = z := by ring
      rw [this, mul_comm, Complex.Gamma_mul_Gamma_one_sub]
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := sin_pi_crit_ne_zero t
    calc chi z * chi (1 - z)
        = ((2 : ℂ) ^ z * (2 : ℂ) ^ (1 - z)) *
          ((Real.pi : ℂ) ^ (z - 1) * (Real.pi : ℂ) ^ (1 - z - 1)) *
          (Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.sin ((Real.pi : ℂ) * (1 - z) / 2)) *
          (Complex.Gamma (1 - z) * Complex.Gamma (1 - (1 - z))) := by
            simp only [chi]
            ring
      _ = 2 * (Real.pi : ℂ)⁻¹ *
          (Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by
            rw [h2, hpi, hsin1, hgam]
      _ = (Real.pi : ℂ)⁻¹ *
          (2 * Complex.sin ((Real.pi : ℂ) * z / 2) * Complex.cos ((Real.pi : ℂ) * z / 2)) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by ring
      _ = (Real.pi : ℂ)⁻¹ * Complex.sin ((Real.pi : ℂ) * z) *
          ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * z)) := by rw [hsin2]
      _ = 1 := by field_simp [hpi0, hsin_ne]
  have hns : (Complex.normSq (chi z) : ℂ) = 1 := by
    rw [← Complex.mul_conj, hconj_chi, hprod]
  have hns_real : Complex.normSq (chi z) = 1 := by exact_mod_cast hns
  rw [Complex.norm_def, hns_real, Real.sqrt_one]

private noncomputable def phi (t : ℝ) : ℝ :=
  2 * Real.arctan (-Real.sin (t * Real.log 2) / (Real.sqrt 2 - Real.cos (t * Real.log 2))) +
    Real.pi

private lemma sqrt_two_sub_cos_pos (x : ℝ) : 0 < Real.sqrt 2 - Real.cos x := by
  have h1 : Real.cos x ≤ 1 := Real.cos_le_one x
  have h2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

private lemma continuous_phi : Continuous phi := by
  unfold phi
  refine Continuous.add (Continuous.mul continuous_const (Real.continuous_arctan.comp ?_))
    continuous_const
  refine Continuous.div ?_ ?_ (fun t => (sqrt_two_sub_cos_pos _).ne')
  · exact (Real.continuous_sin.comp (continuous_id.mul continuous_const)).neg
  · exact continuous_const.sub (Real.continuous_cos.comp (continuous_id.mul continuous_const))

private lemma phi_pos (t : ℝ) : 0 < phi t := by
  unfold phi
  have h := Real.neg_pi_div_two_lt_arctan
    (-Real.sin (t * Real.log 2) / (Real.sqrt 2 - Real.cos (t * Real.log 2)))
  linarith

private lemma neg_gFun_eq_exp_phi (t : ℝ) :
    -gFun (crit t) = Complex.exp ((phi t : ℂ) * Complex.I) := by
  set α : ℝ := t * Real.log 2
  set u : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
  have hu_conj : starRingEnd ℂ u = Complex.exp (-(α : ℂ) * Complex.I) := by
    simp only [u, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring_nf
  have hu_mul_conj : u * starRingEnd ℂ u = 1 := by
    rw [hu_conj, ← Complex.exp_add]
    have : (α : ℂ) * Complex.I + -(α : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  have h2s : (2 : ℂ) ^ (crit t) = (Real.sqrt 2 : ℂ) * u := by
    have h := ofReal_cpow_eq_mul_exp (by norm_num : (0 : ℝ) < 2) (1 / 2) t
    have hcrit : crit t = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      simp [crit]
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2c, hcrit, h]
    congr 1
    have hsqrt : Real.exp (1 / 2 * Real.log 2) = Real.sqrt 2 := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    exact congr_arg Complex.ofReal hsqrt
  have h2s2 : (2 : ℂ) ^ (2 * crit t - 1) = u ^ 2 := by
    have h2 : 2 * crit t - 1 = ((0 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I := by
      simp only [crit]
      push_cast
      ring
    have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
    rw [h2, h2c, ofReal_cpow_eq_mul_exp (by norm_num : (0 : ℝ) < 2) 0 (2 * t)]
    simp only [zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul, sq, u, ← Complex.exp_add]
    congr 1
    simp only [α]
    push_cast
    ring
  set x : ℝ := Real.sqrt 2 - Real.cos α
  set y : ℝ := -Real.sin α
  have hx : 0 < x := sqrt_two_sub_cos_pos α
  set w : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hw_eq : w = (Real.sqrt 2 : ℂ) - u := by
    simp only [w, x, y, u, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    have := congr_arg Complex.re hw0
    simp only [w, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
    linarith
  have hnum : (2 : ℂ) ^ (crit t) - (2 : ℂ) ^ (2 * crit t - 1) = u * w := by
    rw [h2s, h2s2, hw_eq]
    ring
  have hden : (2 : ℂ) ^ (crit t) - 1 = u * starRingEnd ℂ w := by
    rw [h2s, hw_eq, map_sub, Complex.conj_ofReal]
    calc (Real.sqrt 2 : ℂ) * u - 1
        = (Real.sqrt 2 : ℂ) * u - u * starRingEnd ℂ u := by rw [hu_mul_conj]
      _ = u * ((Real.sqrt 2 : ℂ) - starRingEnd ℂ u) := by ring
  have hg : gFun (crit t) = w / starRingEnd ℂ w := by
    rw [gFun, hnum, hden, mul_div_mul_left _ _ hu_ne]
  have hpol : w = (‖w‖ : ℂ) * Complex.exp ((Real.arctan (y / x) : ℂ) * Complex.I) :=
    polar_of_re_pos hx
  have hpol_conj : starRingEnd ℂ w =
      (‖w‖ : ℂ) * Complex.exp (-(Real.arctan (y / x) : ℂ) * Complex.I) := by
    conv_lhs => rw [hpol]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I]
    ring_nf
  have hnorm_ne : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw_ne)
  have hg_exp : gFun (crit t) = Complex.exp (((2 * Real.arctan (y / x) : ℝ) : ℂ) * Complex.I) := by
    rw [hg, hpol_conj]
    conv_lhs => arg 1; rw [hpol]
    rw [mul_div_mul_left _ _ hnorm_ne, ← Complex.exp_sub]
    congr 1
    push_cast
    ring
  rw [hg_exp]
  simp only [phi, α, x, y]
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private noncomputable def theta3 (t : ℝ) : ℝ :=
  Real.arctan (Real.sinh (Real.pi * t / 2) / Real.cosh (Real.pi * t / 2))

private lemma continuous_theta3 : Continuous theta3 := by
  unfold theta3
  refine Real.continuous_arctan.comp (Continuous.div ?_ ?_ fun t => (Real.cosh_pos _).ne')
  · exact Real.continuous_sinh.comp ((continuous_const.mul continuous_id).div_const 2)
  · exact Real.continuous_cosh.comp ((continuous_const.mul continuous_id).div_const 2)

private lemma sin_crit_eq_polar (t : ℝ) :
    Complex.sin ((Real.pi : ℂ) * crit t / 2) =
      (‖Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ : ℂ) *
        Complex.exp ((theta3 t : ℂ) * Complex.I) := by
  set y : ℝ := Real.pi * t / 2
  have harg : (Real.pi : ℂ) * crit t / 2 =
      ((Real.pi / 4 : ℝ) : ℂ) + ((y : ℝ) : ℂ) * Complex.I := by
    simp only [crit, y]
    push_cast
    ring
  have hsin_eq : Complex.sin ((Real.pi : ℂ) * crit t / 2) =
      ((Real.sqrt 2 / 2 * Real.cosh y : ℝ) : ℂ) +
        ((Real.sqrt 2 / 2 * Real.sinh y : ℝ) : ℂ) * Complex.I := by
    rw [harg, Complex.sin_add, Complex.cos_mul_I, Complex.sin_mul_I]
    rw [← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    rw [Real.sin_pi_div_four, Real.cos_pi_div_four]
    push_cast
    ring
  have hx : 0 < Real.sqrt 2 / 2 * Real.cosh y := by
    exact mul_pos (div_pos (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)) (Real.cosh_pos y)
  have hpol := polar_of_re_pos (y := Real.sqrt 2 / 2 * Real.sinh y) hx
  have hrat : (Real.sqrt 2 / 2 * Real.sinh y) / (Real.sqrt 2 / 2 * Real.cosh y) =
      Real.sinh y / Real.cosh y := by
    have hs2 : Real.sqrt 2 / 2 ≠ 0 := by positivity
    exact mul_div_mul_left _ _ hs2
  rw [hrat] at hpol
  simpa only [← hsin_eq, theta3, y] using hpol

private lemma arctan_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.arctan x ≤ x := by
  have hmono : MonotoneOn (fun u => u - Real.arctan u) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (continuous_id.sub Real.continuous_arctan).continuousOn
    · exact fun u _ => ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)).differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun v => v - Real.arctan v) (1 - 1 / (1 + u ^ 2)) u :=
        (hasDerivAt_id u).sub (Real.hasDerivAt_arctan u)
      rw [hd.deriv]
      have h1 : 1 / (1 + u ^ 2) ≤ (1 : ℝ) := by
        rw [div_le_one (by positivity)]
        nlinarith
      linarith
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [Real.arctan_zero, sub_zero] at this
  linarith

private lemma self_sub_arctan_le_cube {x : ℝ} (hx : 0 ≤ x) : x - Real.arctan x ≤ x ^ 3 := by
  have hmono : MonotoneOn (fun u => u ^ 3 - (u - Real.arctan u)) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact ((continuous_pow 3).sub (continuous_id.sub Real.continuous_arctan)).continuousOn
    · intro u _
      have hd : HasDerivAt (fun v => v ^ 3 - (v - Real.arctan v))
          (3 * u ^ 2 - (1 - 1 / (1 + u ^ 2))) u :=
        ((hasDerivAt_pow 3 u).sub ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u))).congr_deriv
          (by ring)
      exact hd.differentiableAt.differentiableWithinAt
    · intro u _
      have hd : HasDerivAt (fun v => v ^ 3 - (v - Real.arctan v))
          (3 * u ^ 2 - (1 - 1 / (1 + u ^ 2))) u :=
        ((hasDerivAt_pow 3 u).sub ((hasDerivAt_id u).sub (Real.hasDerivAt_arctan u))).congr_deriv
          (by ring)
      rw [hd.deriv]
      have hpos : (0 : ℝ) < 1 + u ^ 2 := by positivity
      have h1 : 1 - 1 / (1 + u ^ 2) = u ^ 2 / (1 + u ^ 2) := by
        field_simp [hpos.ne']
        ring
      rw [h1]
      have h2 : u ^ 2 / (1 + u ^ 2) ≤ u ^ 2 := by
        rw [div_le_iff₀ hpos]
        nlinarith
      nlinarith
  have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [zero_pow (by norm_num : 3 ≠ 0), Real.arctan_zero, sub_zero] at this
  linarith

private lemma one_sub_inv_le_log {x : ℝ} (hx : 0 < x) : 1 - x⁻¹ ≤ Real.log x := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h
  linarith

private noncomputable def PhiSeq (n : ℕ) (t : ℝ) : ℝ :=
  -t * Real.log (n + 1 : ℝ) +
    ∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ)))

private lemma GammaSeq_crit_polar (n : ℕ) (t : ℝ) :
    Complex.GammaSeq (1 - crit t) (n + 1) =
      (‖Complex.GammaSeq (1 - crit t) (n + 1)‖ : ℂ) *
        Complex.exp ((PhiSeq n t : ℂ) * Complex.I) := by
  set m : ℝ := (n + 1 : ℝ)
  have hm_pos : 0 < m := by positivity
  have hz : 1 - crit t = ((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
    simp only [crit]
    push_cast
    ring
  have hpow : ((n + 1 : ℕ) : ℂ) ^ (1 - crit t) =
      (Real.exp (1 / 2 * Real.log m) : ℂ) *
        Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) := by
    have hcast : ((n + 1 : ℕ) : ℂ) = (m : ℂ) := by
      simp only [m]
      push_cast
      ring
    rw [hcast, hz]
    exact ofReal_cpow_eq_mul_exp hm_pos (1 / 2) (-t)
  have hfac : ∀ j : ℕ, (1 - crit t) + (j : ℂ) =
      (‖(1 - crit t) + (j : ℂ)‖ : ℂ) *
        Complex.exp ((-(Real.arctan (t / (1 / 2 + (j : ℝ)))) : ℂ) * Complex.I) := by
    intro j
    have hj : (1 - crit t) + (j : ℂ) =
        ((1 / 2 + (j : ℝ) : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I := by
      simp only [crit]
      push_cast
      ring
    have hx : 0 < 1 / 2 + (j : ℝ) := by positivity
    have hpol := polar_of_re_pos (y := -t) hx
    rw [neg_div, Real.arctan_neg] at hpol
    rw [hj]
    simpa only [Complex.ofReal_neg] using hpol
  have hprod : ∏ j ∈ Finset.range (n + 2), ((1 - crit t) + (j : ℂ)) =
      ((∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ : ℝ) : ℂ) *
        Complex.exp
          ((-(∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ))) : ℝ) : ℂ) *
            Complex.I) := by
    rw [Finset.prod_congr rfl fun j _ => hfac j, Finset.prod_mul_distrib]
    congr 1
    · push_cast
      rfl
    · rw [← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_mul, Finset.sum_neg_distrib, Complex.ofReal_sum]
  have hprod_pos : 0 < ∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ := by
    refine Finset.prod_pos fun j _ => norm_pos_iff.mpr ?_
    intro h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, crit_re, Complex.natCast_re,
      Complex.zero_re] at hre
    linarith
  set R : ℝ := Real.exp (1 / 2 * Real.log m) * ((n + 1).factorial : ℝ) /
    ∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖
  have hR_pos : 0 < R := by
    refine div_pos (mul_pos (Real.exp_pos _) (Nat.cast_pos.mpr (Nat.factorial_pos _))) hprod_pos
  have hgs : Complex.GammaSeq (1 - crit t) (n + 1) =
      (R : ℂ) * Complex.exp ((PhiSeq n t : ℂ) * Complex.I) := by
    rw [Complex.GammaSeq, hpow, hprod]
    have hden_ne : ((∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hprod_pos.ne'
    have hexp_ne : Complex.exp
        ((-(∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ))) : ℝ) : ℂ) *
          Complex.I) ≠ 0 := Complex.exp_ne_zero _
    have hRcast : (R : ℂ) = (Real.exp (1 / 2 * Real.log m) : ℂ) * (((n + 1).factorial : ℝ) : ℂ) /
        ((∏ j ∈ Finset.range (n + 2), ‖(1 - crit t) + (j : ℂ)‖ : ℝ) : ℂ) := by
      simp only [R]
      push_cast
      rfl
    have hPhi_exp : Complex.exp ((PhiSeq n t : ℂ) * Complex.I) =
        Complex.exp (((-t * Real.log m : ℝ) : ℂ) * Complex.I) /
        Complex.exp
          ((-(∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ))) : ℝ) : ℂ) *
            Complex.I) := by
      rw [← Complex.exp_sub]
      congr 1
      simp only [PhiSeq, m]
      push_cast
      ring
    rw [hRcast, hPhi_exp]
    simp only [Complex.ofReal_natCast]
    ring
  have hnorm : ‖Complex.GammaSeq (1 - crit t) (n + 1)‖ = R := by
    rw [hgs, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hnorm]
  exact hgs

private noncomputable def PhiDiff (n : ℕ) (t : ℝ) : ℝ :=
  PhiSeq (n + 1) t - PhiSeq n t

private lemma PhiDiff_eq (n : ℕ) (t : ℝ) :
    PhiDiff n t = Real.arctan (t / ((n + 1 : ℝ) + 3 / 2)) -
      t * Real.log (((n + 1 : ℝ) + 1) / (n + 1 : ℝ)) := by
  unfold PhiDiff PhiSeq
  have hsum : ∑ j ∈ Finset.range (n + 3), Real.arctan (t / (1 / 2 + (j : ℝ))) =
      (∑ j ∈ Finset.range (n + 2), Real.arctan (t / (1 / 2 + (j : ℝ)))) +
        Real.arctan (t / (1 / 2 + ((n + 2 : ℕ) : ℝ))) := Finset.sum_range_succ _ _
  have hlog : Real.log (((n + 1 : ℝ) + 1) / (n + 1 : ℝ)) =
      Real.log ((n + 1 : ℕ) + 1 : ℝ) - Real.log (n + 1 : ℝ) := by
    rw [Real.log_div (by positivity) (by positivity)]
    push_cast
    ring_nf
  have harg : (1 / 2 + ((n + 2 : ℕ) : ℝ)) = (n + 1 : ℝ) + 3 / 2 := by
    push_cast
    ring
  rw [hsum, hlog, harg]
  push_cast
  ring

private lemma continuous_PhiSeq (n : ℕ) : Continuous (PhiSeq n) := by
  unfold PhiSeq
  refine (continuous_id.neg.mul continuous_const).add ?_
  refine continuous_finsetSum _ fun j _ => ?_
  exact Real.continuous_arctan.comp (continuous_id.div_const _)

private lemma continuous_PhiDiff (n : ℕ) : Continuous (PhiDiff n) :=
  (continuous_PhiSeq (n + 1)).sub (continuous_PhiSeq n)

private lemma norm_PhiDiff_le {T : ℝ} (hT : 0 ≤ T) (n : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖PhiDiff n t‖ ≤ (T ^ 3 + 3 * T) / ((n + 1 : ℝ) ^ 2) := by
  set m : ℝ := (n + 1 : ℝ)
  have hm1 : (1 : ℝ) ≤ m := by
    simp only [m]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hm_pos : 0 < m := by linarith
  have hm32 : 0 < m + 3 / 2 := by linarith
  have hm1_pos : 0 < m + 1 := by linarith
  set x : ℝ := t / (m + 3 / 2)
  have hx0 : 0 ≤ x := div_nonneg ht0 hm32.le
  rw [PhiDiff_eq, Real.norm_eq_abs]
  have hsplit : Real.arctan x - t * Real.log ((m + 1) / m) =
      (Real.arctan x - x) + (x - t / m) + t * (1 / m - Real.log ((m + 1) / m)) := by ring
  rw [hsplit]
  have h1 : |Real.arctan x - x| ≤ T ^ 3 / m ^ 2 := by
    have ha1 : Real.arctan x ≤ x := arctan_le_self_of_nonneg hx0
    have ha2 : x - Real.arctan x ≤ x ^ 3 := self_sub_arctan_le_cube hx0
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha1)]
    have hx_le : x ≤ T / m := by
      calc t / (m + 3 / 2) ≤ T / (m + 3 / 2) := div_le_div_of_nonneg_right htT hm32.le
        _ ≤ T / m := div_le_div_of_nonneg_left hT hm_pos (by linarith)
    have hpow : x ^ 3 ≤ (T / m) ^ 3 := pow_le_pow_left₀ hx0 hx_le 3
    have hdiv : (T / m) ^ 3 ≤ T ^ 3 / m ^ 2 := by
      rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      have : m ^ 2 ≤ m ^ 3 := by nlinarith
      nlinarith [pow_nonneg hT 3]
    exact ha2.trans (hpow.trans hdiv)
  have h2 : |x - t / m| ≤ 2 * T / m ^ 2 := by
    have heq : x - t / m = -(t * (3 / 2) / (m * (m + 3 / 2))) := by
      simp only [x]
      field_simp [hm_pos.ne', hm32.ne']
      ring
    rw [heq, abs_neg, abs_of_nonneg (by positivity)]
    have hden : m ^ 2 ≤ m * (m + 3 / 2) := by nlinarith
    calc t * (3 / 2) / (m * (m + 3 / 2))
        ≤ T * 2 / (m * (m + 3 / 2)) := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          linarith
      _ ≤ 2 * T / m ^ 2 := by
          rw [mul_comm T 2]
          exact div_le_div_of_nonneg_left (by linarith) (by positivity) hden
  have h3 : |t * (1 / m - Real.log ((m + 1) / m))| ≤ T / m ^ 2 := by
    have hlog_ub : Real.log ((m + 1) / m) ≤ 1 / m := by
      have := Real.log_le_sub_one_of_pos (div_pos hm1_pos hm_pos)
      have heq : (m + 1) / m - 1 = 1 / m := by
        field_simp [hm_pos.ne']
        ring
      linarith
    have hlog_lb : 1 / (m + 1) ≤ Real.log ((m + 1) / m) := by
      have := one_sub_inv_le_log (div_pos hm1_pos hm_pos)
      have heq : 1 - ((m + 1) / m)⁻¹ = 1 / (m + 1) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      linarith
    have hdiff_nonneg : 0 ≤ 1 / m - Real.log ((m + 1) / m) := by linarith
    rw [abs_of_nonneg (mul_nonneg ht0 hdiff_nonneg)]
    have hdiff_le : 1 / m - Real.log ((m + 1) / m) ≤ 1 / m ^ 2 := by
      have hsub : 1 / m - 1 / (m + 1) = 1 / (m * (m + 1)) := by
        field_simp [hm_pos.ne', hm1_pos.ne']
        ring
      have hden : m ^ 2 ≤ m * (m + 1) := by nlinarith
      calc 1 / m - Real.log ((m + 1) / m)
          ≤ 1 / m - 1 / (m + 1) := by linarith
        _ = 1 / (m * (m + 1)) := hsub
        _ ≤ 1 / m ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
    calc t * (1 / m - Real.log ((m + 1) / m))
        ≤ T * (1 / m ^ 2) := mul_le_mul htT hdiff_le hdiff_nonneg hT
      _ = T / m ^ 2 := by ring
  have htri1 := abs_add_le ((Real.arctan x - x) + (x - t / m))
    (t * (1 / m - Real.log ((m + 1) / m)))
  have htri2 := abs_add_le (Real.arctan x - x) (x - t / m)
  calc |(Real.arctan x - x) + (x - t / m) + t * (1 / m - Real.log ((m + 1) / m))|
      ≤ |Real.arctan x - x| + |x - t / m| + |t * (1 / m - Real.log ((m + 1) / m))| := by
        linarith
    _ ≤ T ^ 3 / m ^ 2 + 2 * T / m ^ 2 + T / m ^ 2 := by linarith
    _ = (T ^ 3 + 3 * T) / m ^ 2 := by ring

private lemma summable_inv_succ_sq (C : ℝ) :
    Summable (fun n : ℕ => C / ((n + 1 : ℝ) ^ 2)) := by
  have h0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have h1 : Summable (fun n : ℕ => (1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2)) :=
    h0.comp_injective Nat.succ_injective
  have h2 : Summable (fun n : ℕ => C * ((1 : ℝ) / (((n + 1 : ℕ) : ℝ) ^ 2))) := h1.mul_left C
  refine h2.congr fun n => ?_
  push_cast
  ring

private noncomputable def Phi (t : ℝ) : ℝ :=
  PhiSeq 0 t + ∑' n : ℕ, PhiDiff n t

private lemma summable_PhiDiff {t : ℝ} (ht : 0 ≤ t) : Summable (fun n => PhiDiff n t) := by
  refine Summable.of_norm_bounded (summable_inv_succ_sq (t ^ 3 + 3 * t)) fun n => ?_
  exact norm_PhiDiff_le ht n ht le_rfl

private lemma continuousOn_Phi_Icc {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn Phi (Set.Icc 0 T) := by
  unfold Phi
  refine (continuous_PhiSeq 0).continuousOn.add ?_
  exact continuousOn_tsum (fun n => (continuous_PhiDiff n).continuousOn)
    (summable_inv_succ_sq (T ^ 3 + 3 * T))
    (fun n t ht => norm_PhiDiff_le hT n ht.1 ht.2)

private lemma continuousOn_Phi : ContinuousOn Phi (Set.Ici 0) := by
  intro t ht
  have hT : 0 ≤ t + 1 := by linarith [Set.mem_Ici.mp ht]
  have hc := continuousOn_Phi_Icc hT t ⟨Set.mem_Ici.mp ht, by linarith⟩
  have hnhds : Set.Icc (0 : ℝ) (t + 1) ∈ 𝓝[Set.Ici 0] t := by
    rw [mem_nhdsWithin]
    refine ⟨Set.Iio (t + 1), isOpen_Iio, Set.mem_Iio.mpr (by linarith), ?_⟩
    intro x ⟨hx1, hx2⟩
    exact ⟨Set.mem_Ici.mp hx2, (Set.mem_Iio.mp hx1).le⟩
  exact hc.mono_of_mem_nhdsWithin hnhds

private lemma tendsto_PhiSeq {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun n => PhiSeq n t) Filter.atTop (𝓝 (Phi t)) := by
  have hsum : HasSum (fun n => PhiDiff n t) (∑' n, PhiDiff n t) :=
    (summable_PhiDiff ht).hasSum
  have htel : ∀ N : ℕ, PhiSeq N t = PhiSeq 0 t + ∑ n ∈ Finset.range N, PhiDiff n t := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih, PhiDiff]
      ring
  have h1 : Filter.Tendsto (fun N => PhiSeq 0 t + ∑ n ∈ Finset.range N, PhiDiff n t)
      Filter.atTop (𝓝 (PhiSeq 0 t + ∑' n, PhiDiff n t)) :=
    tendsto_const_nhds.add hsum.tendsto_sum_nat
  simpa only [← htel, Phi] using h1

private lemma Gamma_crit_polar {t : ℝ} (ht : 0 ≤ t) :
    Complex.Gamma (1 - crit t) =
      (‖Complex.Gamma (1 - crit t)‖ : ℂ) * Complex.exp ((Phi t : ℂ) * Complex.I) := by
  have hlim_lhs : Filter.Tendsto (fun n : ℕ => Complex.GammaSeq (1 - crit t) (n + 1))
      Filter.atTop (𝓝 (Complex.Gamma (1 - crit t))) :=
    (Complex.GammaSeq_tendsto_Gamma (1 - crit t)).comp (Filter.tendsto_add_atTop_nat 1)
  have hlim_norm : Filter.Tendsto (fun n : ℕ => (‖Complex.GammaSeq (1 - crit t) (n + 1)‖ : ℂ))
      Filter.atTop (𝓝 ((‖Complex.Gamma (1 - crit t)‖ : ℂ))) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_lhs.norm
  have hlim_exp : Filter.Tendsto (fun n : ℕ => Complex.exp ((PhiSeq n t : ℂ) * Complex.I))
      Filter.atTop (𝓝 (Complex.exp ((Phi t : ℂ) * Complex.I))) := by
    have hc : Continuous (fun r : ℝ => Complex.exp ((r : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
    exact hc.continuousAt.tendsto.comp (tendsto_PhiSeq ht)
  have hlim_rhs := hlim_norm.mul hlim_exp
  have heq : (fun n : ℕ => Complex.GammaSeq (1 - crit t) (n + 1)) =
      (fun n : ℕ => (‖Complex.GammaSeq (1 - crit t) (n + 1)‖ : ℂ) *
        Complex.exp ((PhiSeq n t : ℂ) * Complex.I)) :=
    funext fun n => GammaSeq_crit_polar n t
  rw [heq] at hlim_lhs
  exact tendsto_nhds_unique hlim_lhs hlim_rhs

private lemma sum_Ico_log_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ k ∈ Finset.Ico m (n + 1), (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) =
      Real.log ((n + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top (by omega : m ≤ k + 1), ih]
    ring

private lemma Phi_nat_le {m : ℕ} (hm : 1 ≤ m) :
    Phi (m : ℝ) ≤ (m + 1 : ℝ) * (Real.pi / 2) - (m : ℝ) * Real.log (m : ℝ) := by
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  refine le_of_tendsto (tendsto_PhiSeq hm_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop m] with n hmn
  unfold PhiSeq
  have hsplit : ∑ j ∈ Finset.range (n + 2), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ))) =
      (∑ j ∈ Finset.range (m + 1), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ)))) +
        ∑ j ∈ Finset.Ico (m + 1) (n + 2), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ))) := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m + 1 ≤ n + 2)]
  rw [hsplit]
  have hpart1 : ∑ j ∈ Finset.range (m + 1), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ))) ≤
      (m + 1 : ℝ) * (Real.pi / 2) := by
    calc ∑ j ∈ Finset.range (m + 1), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ)))
        ≤ ∑ _j ∈ Finset.range (m + 1), (Real.pi / 2) :=
          Finset.sum_le_sum fun j _ => (Real.arctan_lt_pi_div_two _).le
      _ = (m + 1 : ℝ) * (Real.pi / 2) := by simp
  have hpart2 : ∑ j ∈ Finset.Ico (m + 1) (n + 2), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ))) ≤
      (m : ℝ) * (Real.log (n + 1 : ℝ) - Real.log (m : ℝ)) := by
    have hbij : ∑ j ∈ Finset.Ico (m + 1) (n + 2), Real.arctan ((m : ℝ) / (1 / 2 + (j : ℝ))) =
        ∑ k ∈ Finset.Ico m (n + 1), Real.arctan ((m : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ))) := by
      refine Finset.sum_nbij (fun j => j - 1) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        omega
      · intro j1 hj1 j2 hj2 h
        simp only [Finset.mem_coe, Finset.mem_Ico] at hj1 hj2
        dsimp only at h
        omega
      · intro k hk
        simp only [Finset.mem_coe, Finset.mem_Ico] at hk
        exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Ico.mpr (by omega)), by simp⟩
      · intro j hj
        rw [Finset.mem_Ico] at hj
        have : j - 1 + 1 = j := by omega
        rw [this]
    rw [hbij]
    calc ∑ k ∈ Finset.Ico m (n + 1), Real.arctan ((m : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ)))
        ≤ ∑ k ∈ Finset.Ico m (n + 1),
            (m : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_Ico] at hk
          have hk1 : 1 ≤ k := le_trans hm hk.1
          have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
          have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
          have harc : Real.arctan ((m : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ))) ≤
              (m : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ)) :=
            arctan_le_self_of_nonneg (by positivity)
          have hinv : (1 : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ)) ≤ 1 / ((k + 1 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left (by norm_num) hk1_pos (by linarith)
          have hlog : 1 / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
            have hl := one_sub_inv_le_log (div_pos hk1_pos hk_pos)
            rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at hl
            have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
              push_cast
              field_simp [hk_pos.ne', (by positivity : (k : ℝ) + 1 ≠ 0)]
              ring
            linarith
          calc Real.arctan ((m : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ)))
              ≤ (m : ℝ) / (1 / 2 + ((k + 1 : ℕ) : ℝ)) := harc
            _ = (m : ℝ) * (1 / (1 / 2 + ((k + 1 : ℕ) : ℝ))) := by ring
            _ ≤ (m : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
                mul_le_mul_of_nonneg_left (hinv.trans hlog) hm_nonneg
      _ = (m : ℝ) * ∑ k ∈ Finset.Ico m (n + 1),
            (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) := by
          rw [← Finset.mul_sum]
      _ = (m : ℝ) * (Real.log (n + 1 : ℝ) - Real.log (m : ℝ)) := by
          rw [sum_Ico_log_sub hmn]
          push_cast
          rfl
  linarith

private noncomputable def psi (t : ℝ) : ℝ :=
  t * Real.log 2 + t * Real.log Real.pi + theta3 t + Phi t

private lemma continuousOn_psi : ContinuousOn psi (Set.Ici 0) := by
  unfold psi
  refine (((continuous_id.mul continuous_const).add
    (continuous_id.mul continuous_const)).add continuous_theta3).continuousOn.add continuousOn_Phi

private lemma chi_crit_eq_exp_psi {t : ℝ} (ht : 0 ≤ t) :
    chi (crit t) = Complex.exp ((psi t : ℂ) * Complex.I) := by
  have h2 : (2 : ℂ) ^ (crit t) =
      (Real.exp (1 / 2 * Real.log 2) : ℂ) *
        Complex.exp ((t * Real.log 2 : ℝ) * Complex.I) := by
    have hcrit : crit t = ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I := by simp [crit]
    rw [hcrit]
    exact ofReal_cpow_eq_mul_exp (by norm_num : (0 : ℝ) < 2) (1 / 2) t
  have hpi : (Real.pi : ℂ) ^ (crit t - 1) =
      (Real.exp (-(1 / 2) * Real.log Real.pi) : ℂ) *
        Complex.exp ((t * Real.log Real.pi : ℝ) * Complex.I) := by
    have hcrit : crit t - 1 = ((-(1 / 2) : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
      simp only [crit]
      push_cast
      ring
    rw [hcrit]
    exact ofReal_cpow_eq_mul_exp Real.pi_pos (-(1 / 2)) t
  have hsin := sin_crit_eq_polar t
  have hgam := Gamma_crit_polar ht
  set R : ℝ := Real.exp (1 / 2 * Real.log 2) * Real.exp (-(1 / 2) * Real.log Real.pi) *
    ‖Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ * ‖Complex.Gamma (1 - crit t)‖
  have hR_nonneg : 0 ≤ R := by positivity
  have hchi : chi (crit t) = (R : ℂ) * Complex.exp ((psi t : ℂ) * Complex.I) := by
    simp only [chi]
    rw [h2, hpi, hsin, hgam]
    have hRcast : (R : ℂ) =
        (Real.exp (1 / 2 * Real.log 2) : ℂ) * (Real.exp (-(1 / 2) * Real.log Real.pi) : ℂ) *
        (‖Complex.sin ((Real.pi : ℂ) * crit t / 2)‖ : ℂ) *
        (‖Complex.Gamma (1 - crit t)‖ : ℂ) := by
      simp only [R]
      push_cast
      rfl
    have hexp : Complex.exp ((psi t : ℂ) * Complex.I) =
        Complex.exp ((t * Real.log 2 : ℝ) * Complex.I) *
        Complex.exp ((t * Real.log Real.pi : ℝ) * Complex.I) *
        Complex.exp ((theta3 t : ℂ) * Complex.I) *
        Complex.exp ((Phi t : ℂ) * Complex.I) := by
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      simp only [psi]
      push_cast
      ring
    rw [hRcast, hexp]
    ring
  have hR_eq : R = 1 := by
    have hnorm := norm_chi_crit t
    rw [hchi, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_nonneg,
      Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    exact hnorm
  rw [hchi, hR_eq, Complex.ofReal_one, one_mul]

private lemma psi_unbounded_below (M R : ℝ) :
    ∃ m : ℕ, R ≤ (m : ℝ) ∧ psi (m : ℝ) ≤ M := by
  set C : ℝ := Real.log 2 + Real.log Real.pi + Real.pi / 2 + 1
  obtain ⟨m, hm⟩ := exists_nat_ge (max 1 (max R (max (Real.exp C) (Real.pi - M))))
  have hm1_r : (1 : ℝ) ≤ (m : ℝ) := (le_max_left _ _).trans hm
  have hm1 : 1 ≤ m := by exact_mod_cast hm1_r
  have hmR : R ≤ (m : ℝ) := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hmC : Real.exp C ≤ (m : ℝ) :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hmM : Real.pi - M ≤ (m : ℝ) :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hm
  have hlogm : C ≤ Real.log (m : ℝ) := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    exact hmC
  have hth3 : theta3 (m : ℝ) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have hphi := Phi_nat_le hm1
  refine ⟨m, hmR, ?_⟩
  unfold psi
  have hmul : (m : ℝ) * (Real.log 2 + Real.log Real.pi + Real.pi / 2 - Real.log (m : ℝ)) ≤
      (m : ℝ) * (-1) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    simp only [C] at hlogm
    linarith
  linarith

private lemma exists_zero_gt (R : ℝ) :
    ∃ t : ℝ, R < t ∧ chi (crit t) + gFun (crit t) = 0 := by
  set t1 : ℝ := max 0 (R + 1)
  have ht1_nonneg : 0 ≤ t1 := le_max_left _ _
  have ht1_gt : R < t1 := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  set F : ℝ → ℝ := fun t => psi t - phi t
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    continuousOn_psi.sub continuous_phi.continuousOn
  set k : ℤ := ⌊F t1 / (2 * Real.pi)⌋ - 1
  set target : ℝ := (k : ℝ) * (2 * Real.pi)
  have htwo_pi : 0 < 2 * Real.pi := by positivity
  have htarget_lt : target < F t1 := by
    have hfl : (⌊F t1 / (2 * Real.pi)⌋ : ℝ) ≤ F t1 / (2 * Real.pi) := Int.floor_le _
    have hk : (k : ℝ) = (⌊F t1 / (2 * Real.pi)⌋ : ℝ) - 1 := by
      simp only [k]
      push_cast
      ring
    have hlt : (k : ℝ) < F t1 / (2 * Real.pi) := by linarith
    have := (lt_div_iff₀ htwo_pi).mp hlt
    simpa only [target] using this
  obtain ⟨m, hm_ge, hpsi_le⟩ := psi_unbounded_below target t1
  set t2 : ℝ := (m : ℝ)
  have hF_t2 : F t2 ≤ target := by
    have hph := phi_pos t2
    simp only [F]
    linarith
  have hsub : Set.Icc t1 t2 ⊆ Set.Ici 0 := fun x hx => le_trans ht1_nonneg hx.1
  have hivt := intermediate_value_Icc' hm_ge (hF_cont.mono hsub)
  have hmem : target ∈ Set.Icc (F t2) (F t1) := ⟨hF_t2, htarget_lt.le⟩
  obtain ⟨t, ht_Icc, hFt⟩ := hivt hmem
  have ht_nonneg : 0 ≤ t := le_trans ht1_nonneg ht_Icc.1
  refine ⟨t, lt_of_lt_of_le ht1_gt ht_Icc.1, ?_⟩
  have hpsi_eq : psi t = phi t + (k : ℝ) * (2 * Real.pi) := by
    simp only [F, target] at hFt
    linarith
  have hchi_eq : chi (crit t) = -gFun (crit t) := by
    rw [chi_crit_eq_exp_psi ht_nonneg, hpsi_eq]
    push_cast
    rw [add_mul, Complex.exp_add, ← neg_gFun_eq_exp_phi t]
    have hper : Complex.exp ((k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I) = 1 := by
      have : (k : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hper, mul_one]
  rw [hchi_eq, neg_add_cancel]

end OMA_mo_209033

theorem OMA.solution : type_of% @OMA.S_mo_209033.main := by
  intro hfin
  obtain ⟨R, hR⟩ := (hfin.image Complex.im).bddAbove
  obtain ⟨t, htR, ht0⟩ := OMA_mo_209033.exists_zero_gt R
  have hmem_S : OMA_mo_209033.crit t ∈
      {s : ℂ | s.re = 1 / 2 ∧
        (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
            Complex.Gamma (1 - s) +
          ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1) = 0} :=
    ⟨OMA_mo_209033.crit_re t, ht0⟩
  have hmem_im : t ∈ Complex.im ''
      {s : ℂ | s.re = 1 / 2 ∧
        (2 : ℂ) ^ s * (Real.pi : ℂ) ^ (s - 1) * Complex.sin ((Real.pi : ℂ) * s / 2) *
            Complex.Gamma (1 - s) +
          ((2 : ℂ) ^ s - (2 : ℂ) ^ (2 * s - 1)) / ((2 : ℂ) ^ s - 1) = 0} :=
    ⟨OMA_mo_209033.crit t, hmem_S, OMA_mo_209033.crit_im t⟩
  linarith [hR hmem_im]
