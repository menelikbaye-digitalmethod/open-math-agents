import OMAStatements.S_mo_307560
import Mathlib

open OMA.S_mo_307560

theorem OMA.AY307560.deriv (p u : ℝ) (hu : 0 < u) :
    HasDerivAt (fun y : ℝ => (6 * Real.log y - 1) / (9 * y) + y ^ 2 / 9 -
        p * ((3 * Real.log y - 2) / (9 * y ^ 2) + 2 * y / 9))
      ((u - p) * (7 / (9 * u ^ 3) + 2 / 9 - 2 * Real.log u / (3 * u ^ 3))) u := by
  have h1 := (((Real.hasDerivAt_log hu.ne').const_mul 6).sub_const 1).div
    ((hasDerivAt_id' u).const_mul 9) (by positivity)
  have h2 := (hasDerivAt_pow 2 u).div_const 9
  have h3 := (((Real.hasDerivAt_log hu.ne').const_mul 3).sub_const 2).div
    ((hasDerivAt_pow 2 u).const_mul 9) (by positivity)
  have h4 := ((hasDerivAt_id' u).const_mul 2).div_const 9
  have := (h1.add h2).sub ((h3.add h4).const_mul p)
  refine this.congr_deriv ?_
  field_simp
  ring

theorem OMA.solution : type_of% @OMA.S_mo_307560.main := by
  intro p hp
  have hpos : ∀ x ∈ Set.uIcc p 1, 0 < x := by
    intro x hx
    rcases Set.mem_uIcc.1 hx with h | h
    · linarith [h.1]
    · linarith [h.1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => OMA.AY307560.deriv p x (hpos x hx))]
  · simp only [Real.log_one]
    field_simp
    ring
  · apply ContinuousOn.intervalIntegrable
    intro x hx
    have hx0 := hpos x hx
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := simp [hx0.ne'])
