import OMAStatements.S_mo_207095
import Mathlib
open MeasureTheory Set

namespace OMA.P207095
noncomputable def Bf (a b : ℝ) : ℝ := ∫ u in (0:ℝ)..1, u ^ (a - 1) * (1 - u) ^ (b - 1)

lemma Bf_gamma (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Bf a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have h := Complex.betaIntegral_eq_Gamma_mul_div (a : ℂ) (b : ℂ) (by simpa using ha) (by simpa using hb)
  have h2 : Complex.betaIntegral (a : ℂ) (b : ℂ) = (Bf a b : ℂ) := by
    unfold Complex.betaIntegral Bf
    rw [intervalIntegral.integral_ofReal.symm]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only []
    push_cast
    rw [Complex.ofReal_cpow hx.1, Complex.ofReal_cpow (by linarith [hx.2])]
    push_cast; ring_nf
  rw [h2] at h
  have h3 : ((a : ℂ) + (b : ℂ)) = ((a + b : ℝ) : ℂ) := by push_cast; ring
  rw [h3] at h
  simp only [Complex.Gamma_ofReal] at h
  exact_mod_cast h

lemma subst_int (s : ℝ) (hs : 0 ≤ s) :
    ∫ x in (0:ℝ)..1, x ^ s / Real.sqrt (1 - x ^ 4) = (1/4) * Bf ((s+1)/4) (1/2) := by
  have himg : (fun u : ℝ => u ^ (1/4:ℝ)) '' Ioo 0 1 = Ioo 0 1 := by
    ext x; constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨Real.rpow_pos_of_pos hu.1 _, Real.rpow_lt_one hu.1.le hu.2 (by norm_num)⟩
    · intro hx
      refine ⟨x ^ 4, ⟨by have := hx.1; positivity, ?_⟩, ?_⟩
      · exact pow_lt_one₀ hx.1.le hx.2 (by norm_num)
      · show (x^4)^(1/4:ℝ) = x
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.1.le]; norm_num
  have key := integral_image_eq_integral_abs_deriv_smul (s := Ioo (0:ℝ) 1)
    (f := fun u : ℝ => u ^ (1/4:ℝ)) (f' := fun u => (1/4:ℝ) * u ^ ((1/4:ℝ) - 1)) measurableSet_Ioo
    (fun u hu => (Real.hasDerivAt_rpow_const (Or.inl hu.1.ne')).hasDerivWithinAt)
    (fun a ha b hb hab => Real.rpow_left_injOn (by norm_num : (1/4:ℝ) ≠ 0) (le_of_lt ha.1) (le_of_lt hb.1) hab)
    (fun x => x ^ s / Real.sqrt (1 - x ^ 4))
  rw [himg] at key
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, key]
  unfold Bf
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro u hu
  have hu0 : 0 < u := hu.1
  have hu1 : 0 < 1 - u := by linarith [hu.2]
  have e1 : (u^(1/4:ℝ))^s = u^(s/4) := by rw [← Real.rpow_mul hu0.le]; congr 1; ring
  have e2 : (u^(1/4:ℝ))^4 = u := by rw [← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have e3 : 1/Real.sqrt (1-u) = (1-u)^((1/2:ℝ)-1) := by
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_mul hu1.le]; norm_num
  have e4 : u ^ ((1/4:ℝ) - 1) * u ^ (s/4) = u ^ ((s+1)/4 - 1) := by
    rw [← Real.rpow_add hu0]; congr 1; ring
  have hpos : 0 < (1/4:ℝ) * u ^ ((1/4:ℝ) - 1) := by positivity
  simp only [smul_eq_mul]
  rw [abs_of_pos hpos, e1, e2, div_eq_mul_one_div (u ^ (s/4)), e3]
  rw [← e4]; ring

lemma final_calc : ((1:ℝ)/4 * Bf (1/4) (1/2)) * ((1:ℝ)/4 * Bf (3/4) (1/2)) = Real.pi / 4 := by
  have h1 : Bf (1/4) (1/2) = Real.Gamma (1/4) * Real.Gamma (1/2) / Real.Gamma (3/4) := by
    have := Bf_gamma (1/4) (1/2) (by norm_num) (by norm_num)
    rwa [show (1/4:ℝ) + 1/2 = 3/4 by norm_num] at this
  have h2 : Bf (3/4) (1/2) = Real.Gamma (3/4) * Real.Gamma (1/2) / Real.Gamma (1/4 + 1) := by
    have := Bf_gamma (3/4) (1/2) (by norm_num) (by norm_num)
    rwa [show (3/4:ℝ) + 1/2 = 1/4 + 1 by norm_num] at this
  rw [h1, h2, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  have g1 : 0 < Real.Gamma (1/4) := Real.Gamma_pos_of_pos (by norm_num)
  have g2 : 0 < Real.Gamma (3/4) := Real.Gamma_pos_of_pos (by norm_num)
  have hs : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  field_simp
  nlinarith [hs]

end OMA.P207095

open OMA.S_mo_207095 in
theorem OMA.solution : type_of% @OMA.S_mo_207095.main := by
  have s0 := OMA.P207095.subst_int 0 le_rfl
  have s2 := OMA.P207095.subst_int 2 (by norm_num)
  rw [show ((0:ℝ)+1)/4 = 1/4 by norm_num] at s0
  rw [show ((2:ℝ)+1)/4 = 3/4 by norm_num] at s2
  simp only [Real.rpow_zero, Real.rpow_two] at s0 s2
  rw [s0, s2]
  exact OMA.P207095.final_calc
