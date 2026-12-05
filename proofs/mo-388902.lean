import OMAStatements.S_mo_388902
import Mathlib

open OMA.S_mo_388902

theorem deriv_mob (a b c d u : ℂ) (hdet : a * d - b * c = 1) (h : c * u + d ≠ 0) :
    deriv (fun x : ℂ => (a * x + b) / (c * x + d)) u = 1 / (c * u + d) ^ 2 := by
  have h1 : HasDerivAt (fun x : ℂ => a * x + b) a u := by
    simpa using ((hasDerivAt_id u).const_mul a).add_const b
  have h2 : HasDerivAt (fun x : ℂ => c * x + d) c u := by
    simpa using ((hasDerivAt_id u).const_mul c).add_const d
  have h3 : HasDerivAt (fun x : ℂ => (a * x + b) / (c * x + d))
      ((a * (c * u + d) - (a * u + b) * c) / (c * u + d) ^ 2) u := h1.div h2 h
  rw [h3.deriv]
  field_simp
  linear_combination hdet

theorem norm_half (v : ℂ) (h : v ≠ 0) : ‖(1 / v ^ 2) ^ (1 / 2 : ℂ)‖ = 1 / ‖v‖ := by
  have hv : (1 / v ^ 2) ≠ 0 := by simpa using h
  rw [Complex.norm_cpow_of_ne_zero hv]
  have hre : (1 / 2 : ℂ).re = 1 / 2 := by norm_num
  have him : (1 / 2 : ℂ).im = 0 := by norm_num
  rw [hre, him, mul_zero, Real.exp_zero, div_one, ← Real.sqrt_eq_rpow, norm_div, norm_one, norm_pow,
    Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq (norm_nonneg v)]

theorem OMA.solution : type_of% @OMA.S_mo_388902.main := by
  intro a b c d z w hdet hz hw
  rw [deriv_mob a b c d z hdet hz, deriv_mob a b c d w hdet hw, norm_half _ hz, norm_half _ hw]
  have key : (a * z + b) / (c * z + d) - (a * w + b) / (c * w + d)
      = (z - w) * (1 / (c * z + d)) * (1 / (c * w + d)) := by
    rw [div_sub_div _ _ hz hw, show (a * z + b) * (c * w + d) - (c * z + d) * (a * w + b) = z - w by
      linear_combination (z - w) * hdet]
    field_simp
  rw [key, norm_mul, norm_mul, norm_div, norm_div, norm_one]
