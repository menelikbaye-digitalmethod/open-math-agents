import OMAStatements.S_mo_249509
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249509.main := by
  intro p h1 h2
  refine ⟨fun x hx => (Real.contDiffAt_rpow_const_of_ne hx.ne').contDiffWithinAt,
    fun x hx => ⟨Real.rpow_pos_of_pos hx p, ?_⟩⟩
  have e : deriv (fun y : ℝ => y ^ p) = fun y => p * y ^ (p - 1) :=
    funext fun y => Real.deriv_rpow_const y p
  rw [e, deriv_const_mul_field']
  simp only [Real.deriv_rpow_const, Real.rpow_sub hx, Real.rpow_one]
  have : x ^ p - x * (p * (x ^ p / x)) - x ^ 2 * (p * ((p - 1) * (x ^ p / x / x))) =
      x ^ p * (1 - p ^ 2) := by field_simp; ring
  rw [this]
  exact mul_nonneg (Real.rpow_pos_of_pos hx p).le (by nlinarith)
