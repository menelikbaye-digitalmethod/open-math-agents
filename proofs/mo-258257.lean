import OMAStatements.S_mo_258257
import Mathlib

namespace OMA.P_mo_258257

open OMA.S_mo_258257

/-- A symmetric doubly stochastic transition matrix on three states. -/
noncomputable def P0 : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/2, 1/10, 2/5; 1/10, 4/5, 1/10; 2/5, 1/10, 1/2]

/-- Its stationary distribution, the uniform one. -/
noncomputable def pi0 : Fin 3 → ℝ := fun _ => 1/3

lemma stoch : IsPosStochastic P0 := by
  refine ⟨fun a b => ?_, fun a => ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [P0]
  · fin_cases a <;> simp [P0, Fin.sum_univ_three] <;> norm_num

lemma stat : IsStationary pi0 P0 := by
  refine ⟨fun a => ?_, ?_, fun b => ?_⟩
  · simp [pi0]
  · simp [pi0]
  · fin_cases b <;> simp [pi0, P0, Fin.sum_univ_three] <;> norm_num

lemma cov_pos : 0 < cov01 pi0 P0 := by
  simp [cov01, mean, val, pi0, P0, Fin.sum_univ_three]
  norm_num

lemma joint_lt : jointAbove pi0 P0 2 1 < probAbove pi0 2 * probAbove pi0 1 := by
  simp [jointAbove, probAbove, pi0, P0, Fin.sum_univ_three]
  norm_num

end OMA.P_mo_258257

open OMA.S_mo_258257 OMA.P_mo_258257 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258257.main) := by
  intro h
  have := h 3 P0 pi0 stoch stat cov_pos 2 1
  linarith [joint_lt]
