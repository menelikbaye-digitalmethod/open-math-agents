import OMAStatements.S_arxiv_2611_02025
import Mathlib

open OMA.S_arxiv_2611_02025

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_02025.main := by
  intro ε hε
  dsimp only
  set a := Real.sqrt (ε - 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hrt2_ge1 : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hrt2_le2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]; norm_num
  have hsum_eq : a / Real.sqrt 2 + a / Real.sqrt 2 = Real.sqrt 2 * a := by
    field_simp; nlinarith [hsq2]
  have hF_val : F a (a / Real.sqrt 2) (a / Real.sqrt 2) = Real.sqrt 2 * a := by
    unfold F
    have hzero : a ^ 2 - (a / Real.sqrt 2) ^ 2 - (a / Real.sqrt 2) ^ 2 = 0 := by
      rw [div_pow, hsq2]; ring
    rw [hzero, max_self, zero_div, add_zero, hsum_eq]
  have hΦ_val : Φ₁ a (a / Real.sqrt 2) = Real.sqrt 2 * a := by
    unfold Φ₁
    have hsq_eq : a ^ 2 - (a / Real.sqrt 2) ^ 2 = (a / Real.sqrt 2) ^ 2 := by
      rw [div_pow, hsq2]; ring
    rw [hsq_eq, Real.sqrt_sq (by positivity), hsum_eq]
  refine ⟨⟨⟨a / Real.sqrt 2, Set.mem_Ici.mpr (by positivity), hF_val⟩, ?_⟩, hF_val,
          ⟨⟨a / Real.sqrt 2, ⟨by positivity, ?_⟩, hΦ_val⟩, ?_⟩, hΦ_val⟩
  · rintro _ ⟨z₂, hz₂, rfl⟩
    change 0 ≤ z₂ at hz₂
    unfold F
    have hden_pos : 0 < max z₂ (a / 2) := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    by_cases hle : a / Real.sqrt 2 ≤ z₂
    · have hdiv : 0 ≤ max (a ^ 2 - (a / Real.sqrt 2) ^ 2 - z₂ ^ 2) 0 / max z₂ (a / 2) :=
        div_nonneg (le_max_right _ _) hden_pos.le
      linarith
    · push Not at hle
      have hfac : a ^ 2 - (a / Real.sqrt 2) ^ 2 - z₂ ^ 2 =
          (a / Real.sqrt 2 - z₂) * (a / Real.sqrt 2 + z₂) := by
        calc a ^ 2 - (a / Real.sqrt 2) ^ 2 - z₂ ^ 2
            = (a / Real.sqrt 2) ^ 2 - z₂ ^ 2 := by rw [div_pow, hsq2]; ring
          _ = (a / Real.sqrt 2 - z₂) * (a / Real.sqrt 2 + z₂) := by ring
      have hhalf_le : a / 2 ≤ a / Real.sqrt 2 :=
        div_le_div_of_nonneg_left ha.le hrt2_pos hrt2_le2
      have hden_le : max z₂ (a / 2) ≤ a / Real.sqrt 2 + z₂ := by
        rw [max_le_iff]
        exact ⟨by linarith [div_pos ha hrt2_pos], by linarith⟩
      have hdiv_ge : a / Real.sqrt 2 - z₂ ≤
          (a ^ 2 - (a / Real.sqrt 2) ^ 2 - z₂ ^ 2) / max z₂ (a / 2) := by
        rw [le_div_iff₀ hden_pos, hfac]
        exact mul_le_mul_of_nonneg_left hden_le (by linarith)
      have hmax_ge : (a ^ 2 - (a / Real.sqrt 2) ^ 2 - z₂ ^ 2) / max z₂ (a / 2) ≤
          max (a ^ 2 - (a / Real.sqrt 2) ^ 2 - z₂ ^ 2) 0 / max z₂ (a / 2) :=
        div_le_div_of_nonneg_right (le_max_left _ _) hden_pos.le
      linarith
  · exact div_le_self ha.le hrt2_ge1
  · rintro _ ⟨z, ⟨hz0, hza⟩, rfl⟩
    unfold Φ₁
    set w := Real.sqrt (a ^ 2 - z ^ 2)
    have hw_nonneg : 0 ≤ w := Real.sqrt_nonneg _
    have hw_sq : w ^ 2 = a ^ 2 - z ^ 2 := Real.sq_sqrt (by nlinarith)
    have hsq_le : (z + w) ^ 2 ≤ (Real.sqrt 2 * a) ^ 2 := by
      rw [mul_pow, hsq2]
      nlinarith [sq_nonneg (z - w)]
    nlinarith [mul_pos hrt2_pos ha]
