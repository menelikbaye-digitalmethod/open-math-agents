import OMAStatements.S_mo_368353
import Mathlib
open MeasureTheory Complex OMA.S_mo_368353

theorem OMA.solution : type_of% @OMA.S_mo_368353.main := by
  constructor
  · intro D _ L T F rad freq hr hf
    simp [hf, hr]
  let f := fun x : ℝ => exp (-(1/2 : ℂ) * (x : ℂ)^2)
  let A : ℂ := (Real.pi / (1/2 : ℂ)) ^ (1/2 : ℂ)
  have hb : 0 < (1/2 : ℂ).re := by norm_num
  have J : (∫ x, f x) = A := integral_gaussian_complex hb
  have AA : A * A = Real.pi / (1/2 : ℂ) := by
    dsimp [A]
    rw [← Complex.cpow_add]
    · norm_num
    · exact div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num)
  have hA : A ≠ 0 := by
    intro h
    rw [h, zero_mul] at AA
    exact (div_ne_zero (by exact_mod_cast Real.pi_ne_zero) (by norm_num) : (Real.pi : ℂ) / (1/2) ≠ 0) AA.symm
  have hf : Integrable f := by by_contra h; exact hA (J.symm.trans (integral_undef h))
  have H : hat f = fun ξ => A * f ξ := by
    funext ξ
    unfold hat
    convert fourierIntegral_gaussian hb (-(ξ : ℂ)) using 1
    · apply integral_congr_ae; filter_upwards with x; dsimp [f]; rw [mul_comm]; congr 2; ring
    · dsimp [A,f]; congr 2; ring
  intro hyp
  have hi : Integrable (hat f) := H ▸ hf.const_mul A
  have e := hyp f (by dsimp [f]; fun_prop) hf hi 0
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one] at e
  rw [H, integral_const_mul, J, AA] at e
  norm_num [f] at e
  have t := congrArg Complex.re e
  simp [Complex.div_re] at t
  linarith [Real.pi_gt_three]
