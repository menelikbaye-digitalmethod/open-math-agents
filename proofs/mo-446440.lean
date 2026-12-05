import OMAStatements.S_mo_446440
import Mathlib
open Real

theorem OMA.solution : type_of% @OMA.S_mo_446440.main := by
  intro a b ep el k1 k3 E u hab hu heq v hv
  have huc := hu.continuous
  have hdc := hu.continuous_deriv (by norm_num)
  have hvc := hv.continuous
  have hvdc := hv.continuous_deriv (by norm_num)
  let K := fun x => k1 * (cos (u x))^2 + k3 * (sin (u x))^2
  let B := fun x => (k3-k1) * sin (u x) * cos (u x)
  let P := fun x => (ep-el) * E^2 * sin (u x) * cos (u x)
  change (∫ x in a..b, K x * deriv u x * deriv v x + (B x * (deriv u x)^2 - P x) * v x) = _
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := fun x => K x * deriv u x * v x) hab.le
  · apply Continuous.continuousOn
    dsimp [K]; fun_prop
  · intro x hx
    have ux := (hu.differentiable (by norm_num) x).hasDerivAt
    have hud : ContDiff ℝ 1 (deriv u) := by
      apply ContDiff.deriv'
      exact hu.of_le (by norm_num)
    have dux := (hud.differentiable (by norm_num) x).hasDerivAt
    have vx := (hv.differentiable (by norm_num) x).hasDerivAt
    have hk : HasDerivAt K (2 * B x * deriv u x) x := by
      have ht := ((((Real.hasDerivAt_cos (u x)).comp x ux).pow 2).const_mul k1).add
        ((((Real.hasDerivAt_sin (u x)).comp x ux).pow 2).const_mul k3)
      apply HasDerivAt.congr_deriv ht
      dsimp [B, Function.comp_def]
      ring
    have h : P x + B x * (deriv u x)^2 + K x * deriv (deriv u) x = 0 := heq x hx
    have hd := (hk.fun_mul dux).fun_mul vx
    apply HasDerivAt.congr_deriv hd
    linear_combination v x * h
  · apply Continuous.intervalIntegrable
    dsimp [K,B,P]; fun_prop
