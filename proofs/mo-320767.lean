import OMAStatements.S_mo_320767
import Mathlib

namespace OMA.W227_320767

noncomputable def P : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.inr ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem P_apply (v : ℝ × ℝ) : P v = (0, v.2) := rfl

theorem norm_P : ‖P‖ = 1 := by
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v => ?_)
    rw [P_apply, one_mul, Prod.norm_def, Prod.norm_def, norm_zero]
    exact max_le (le_max_of_le_left (norm_nonneg _)) (le_max_right _ _)
  · have h := P.le_opNorm ((0 : ℝ), (1 : ℝ))
    rw [P_apply] at h
    simpa [Prod.norm_def] using h

end OMA.W227_320767

open OMA.W227_320767 in
theorem OMA.solution : type_of% @OMA.S_mo_320767.main := by
  refine ⟨ContinuousLinearMap.id ℝ _, (1/10 : ℝ) • ContinuousLinearMap.id ℝ _,
    (1/10 : ℝ) • P, ((1 : ℝ), (0 : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ContinuousLinearMap.norm_id
  · simp [Prod.norm_def]
  · rw [norm_smul, ContinuousLinearMap.norm_id]
    norm_num
  · rw [norm_smul, norm_P, ContinuousLinearMap.norm_id]
    norm_num
  · simp only [OMA.S_mo_320767.symmetricError, OMA.S_mo_320767.relu,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    norm_num [Prod.norm_def]
  · simp only [OMA.S_mo_320767.symmetricError, OMA.S_mo_320767.relu,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply, P_apply]
    norm_num [Prod.norm_def]
