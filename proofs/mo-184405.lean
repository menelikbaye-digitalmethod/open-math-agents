import OMAStatements.S_mo_184405
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_184405.main := by
  refine ⟨0, 0, 0, 1, 1, 1, 1, by norm_num, by norm_num, ?_,
    fun ε _ => ε⁻¹, fun ε _ => ε⁻¹, ?_, ?_⟩
  · intro x
    simp
  · intro ε hε
    simp [contDiff_const, hε.ne']
  · intro M δ hδ
    let K : ℝ := max 1 (max M (2 / δ))
    have h1 : 1 ≤ K := le_max_left _ _
    have hM : M ≤ K := (le_max_left _ _).trans (le_max_right _ _)
    have hδK : 2 / δ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
    have hK : 0 < K + 1 := by linarith
    have hKδ : 2 ≤ K * δ := (div_le_iff₀ hδ).mp hδK
    refine ⟨(K + 1)⁻¹, inv_pos.mpr hK, ?_, ?_, ?_⟩
    · rw [inv_eq_one_div, div_lt_iff₀ hK]
      linarith
    all_goals
      simp only [inv_inv, intervalIntegral.integral_const, sub_zero, one_smul]
      nlinarith [sq_nonneg K]
