import OMAStatements.S_mo_149393
import Mathlib
open MeasureTheory
theorem OMA.solution : type_of% @OMA.S_mo_149393.main := by
  intro X E _ _ μ a ha ha0 T s t C hs ht hC hP f hf hi
  let k := Real.exp (s^2 / (4*t))
  let b := fun x => Real.exp (-t * (a x)^2 + s * a x)
  have hb : Measurable b := by dsimp [b]; fun_prop
  have hbk (x) : b x ≤ k := by
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ (by positivity : 0 < 4*t)).2
    nlinarith [sq_nonneg (2*t*a x - s)]
  let g := fun x => (b x : ℂ) * f x
  have hm : AEStronglyMeasurable g μ := by
    apply AEStronglyMeasurable.mul _ hf
    exact (Complex.continuous_ofReal.measurable.comp hb).aestronglyMeasurable
  have hdom (x) : ‖g x‖^2 ≤ k^2 * ‖f x‖^2 := by
    have hx : 0 < b x := Real.exp_pos _
    simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hx, mul_pow]
    gcongr
    exact hbk x
  have hi' := hi.const_mul (k^2)
  have hg : Integrable (fun x => ‖g x‖^2) μ := by
    apply hi'.mono' (hm.norm.pow 2)
    filter_upwards with x
    change ‖(‖g x‖^2 : ℝ)‖ ≤ k^2 * ‖f x‖^2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (‖g x‖))]
    exact hdom x
  have he := integral_mono hg hi' hdom
  rw [integral_const_mul] at he
  have hp := hP g hm hg
  have eq : (fun x => (Real.exp (-s * a x) : ℂ) * g x) = (fun x => (Real.exp (-t * (a x)^2) : ℂ) * f x) := by
    funext x
    simp only [g, b, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    ring_nf
  rw [eq] at hp
  apply hp.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  have hk : 0 ≤ k := (Real.exp_pos _).le
  simpa [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk, k] using Real.sqrt_le_sqrt he
