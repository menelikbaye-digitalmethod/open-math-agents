import OMAStatements.S_mo_409573
import Mathlib

open Complex

private lemma prod_id (t : ℂ) (h0 : t ≠ 0) (h1 : t ≠ 1) (h2 : t ≠ 2) (h3 : t ≠ 3) :
    (t - 2) * (1 - t) * (riemannZeta t * riemannZeta (3 - t)) =
      4 * (Real.pi : ℂ) ^ 2 * (riemannZeta (t - 2) * riemannZeta (1 - t)) := by
  have a0 : t - 2 ≠ 0 := sub_ne_zero.mpr h2
  have b0 : 1 - t ≠ 0 := sub_ne_zero.mpr h1.symm
  have hGt := Gammaℝ_add_two a0
  have hG3 := Gammaℝ_add_two b0
  rw [show t - 2 + 2 = t by ring] at hGt
  rw [show 1 - t + 2 = 3 - t by ring] at hG3
  rw [riemannZeta_def_of_ne_zero h0, riemannZeta_def_of_ne_zero (sub_ne_zero.mpr h3.symm),
    riemannZeta_def_of_ne_zero a0, riemannZeta_def_of_ne_zero b0, hGt, hG3,
    show (3 : ℂ) - t = 1 - (t - 2) by ring, completedRiemannZeta_one_sub,
    completedRiemannZeta_one_sub]
  have hp : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hA : Gammaℝ (t - 2) = 0; · simp [hA]
  by_cases hB : Gammaℝ (1 - t) = 0; · simp [hB]
  field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_409573.main := by
  intro s h0 h1 h2 h3 hz0 hz1 hz2 hz3
  unfold OMA.S_mo_409573.z
  have hi := hasDerivAt_id s
  have dZ {w} (hw : w ≠ 1) := (differentiableAt_riemannZeta hw).hasDerivAt
  have dF := ((hi.sub_const 2).mul (hi.const_sub 1)).mul
    ((dZ h1).mul ((dZ fun (h : 3 - s = 1) => h2 (by linear_combination -h)).comp s (hi.const_sub 3)))
  have dG := (((dZ fun (h : s - 2 = 1) => h3 (by linear_combination h)).comp s (hi.sub_const 2)).mul
    ((dZ fun (h : 1 - s = 1) => h0 (by linear_combination -h)).comp s (hi.const_sub 1))).const_mul (4 * (Real.pi : ℂ) ^ 2)
  have hE := (dG.unique (dF.congr_of_eventuallyEq <| by
    filter_upwards [isOpen_ne.eventually_mem h0, isOpen_ne.eventually_mem h1,
      isOpen_ne.eventually_mem h2, isOpen_ne.eventually_mem h3] with t a b c d
    exact (prod_id t a b c d).symm)).symm
  simp only [Pi.mul_apply, Function.comp, id] at hE
  have : s - 1 ≠ 0 := sub_ne_zero.mpr h1
  have : s - 2 ≠ 0 := sub_ne_zero.mpr h2
  field_simp
  linear_combination -(riemannZeta (s - 2) * riemannZeta (1 - s)) * hE +
    (deriv riemannZeta (s - 2) * riemannZeta (1 - s) - riemannZeta (s - 2) * deriv riemannZeta (1 - s)) *
      prod_id s h0 h1 h2 h3
