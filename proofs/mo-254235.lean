import OMAStatements.S_mo_254235
import Mathlib

/-!
Proof of mo-254235. The reflections `X t = !![cos t, sin t; sin t, -cos t]` satisfy `X t ^ 2 = 1`,
so `X ^ 3 - X = 0`, and with `Y t = X' t = !![-sin t, cos t; cos t, sin t]` we get `X' = Y` and
`Y' = -X`. The solution is `2π`-periodic and nonconstant; `X t` is diagonal only when `sin t = 0`
and `Y t` only when `cos t = 0`.
-/

namespace OMA.P_mo_254235

open Real

noncomputable def Xm (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![cos t, sin t; sin t, -cos t]
noncomputable def Ym (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![-sin t, cos t; cos t, sin t]

theorem cube (t : ℝ) : Xm t ^ 3 = Xm t := by
  have h := sin_sq_add_cos_sq t
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Xm, pow_succ, Matrix.mul_apply, Fin.sum_univ_two] <;>
    first | linear_combination cos t * h | linear_combination sin t * h |
      linear_combination -cos t * h | linear_combination -sin t * h

end OMA.P_mo_254235

open Real OMA.P_mo_254235 in
theorem OMA.solution : type_of% @OMA.S_mo_254235.main := by
  refine ⟨Xm, Ym, 2 * π, by positivity, ?_, ?_, ⟨0, π, ?_⟩, ?_, ?_⟩
  · intro t; simp [Xm, cos_add_two_pi, sin_add_two_pi]
  · intro t; simp [Ym, cos_add_two_pi, sin_add_two_pi]
  · intro h
    have := congrArg (fun p => p.1 0 0) h
    simp [Xm] at this
    norm_num at this
  · intro t i j
    rw [cube, sub_self, sub_zero]
    constructor
    · fin_cases i <;> fin_cases j <;> simp [Xm, Ym]
      · exact hasDerivAt_cos t
      · exact hasDerivAt_sin t
      · exact hasDerivAt_sin t
      · exact ((hasDerivAt_cos t).neg).congr_deriv (by simp)
    · fin_cases i <;> fin_cases j <;> simp [Xm, Ym]
      · exact ((hasDerivAt_sin t).neg).congr_deriv (by simp)
      · exact hasDerivAt_cos t
      · exact hasDerivAt_cos t
      · exact hasDerivAt_sin t
  · intro t ⟨hX, hY⟩
    have h1 : sin t = 0 := by
      have := hX (i := 0) (j := 1) (by decide)
      simpa [Xm] using this
    have h2 : cos t = 0 := by
      have := hY (i := 0) (j := 1) (by decide)
      simpa [Ym] using this
    have := sin_sq_add_cos_sq t
    rw [h1, h2] at this
    norm_num at this
