import OMAStatements.S_mo_472231
import Mathlib

/-!
Proof of mo-472231. For `n = 1` the bent vector `(1, 1, 1, -1)` splits into
`w₀ = (1, 1, 0, 0)` and `w₁ = (0, 0, 1, -1)`; their transforms are `(1, 0, 1, 0)` and
`(0, 1, 0, -1)`, and the transform of the sum is `(1, 1, 1, -1)`.
-/

open OMA.S_mo_472231

namespace OMA.P_mo_472231

noncomputable def w (j : Fin 2) (s : Fin (2 ^ (2 * 1))) : ℝ :=
  if j = 0 then (if s.val < 2 then 1 else 0)
  else (if s.val = 2 then 1 else if s.val = 3 then -1 else 0)

theorem hr : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem e4 (f : Fin (2 ^ (2 * 1)) → ℝ) : ∑ t, f t = f 0 + f 1 + f 2 + f 3 :=
  Fin.sum_univ_four f

end OMA.P_mo_472231

open OMA.P_mo_472231 in
theorem OMA.solution : type_of% @OMA.S_mo_472231.main := by
  refine ⟨1, 2, w, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h0
    fin_cases j
    · have := congrFun h0 0; simp [w] at this
    · have := congrFun h0 2; simp [w] at this
  · intro j s
    fin_cases j <;> fin_cases s <;> simp [w]
  · intro j s
    fin_cases j <;> fin_cases s <;> simp [hmul, e4, Fin.sum_univ_four, hpow, h, w] <;> norm_num [hr]
  · rw [Fin.sum_univ_two, e4, e4]; simp [w]; norm_num
  · intro s
    fin_cases s <;> simp [Fin.sum_univ_two, w]
  · intro s
    fin_cases s <;> simp [hmul, e4, Fin.sum_univ_four, hpow, h, w, Fin.sum_univ_two] <;> norm_num [hr]
