import OMAStatements.S_mo_82223
import Mathlib

open OMA.S_mo_82223

private noncomputable def w : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 3 / 12 | 0, 1 => 1 / 12 | 0, 2 => 0
  | 1, 0 => 1 / 12 | 1, 1 => 2 / 12 | 1, 2 => 1 / 12
  | 2, 0 => 0 | 2, 1 => 1 / 12 | 2, 2 => 3 / 12

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82223.main) := by
  intro h
  have hw0 (i j : Fin 3) : 0 ≤ w i j := by fin_cases i <;> fin_cases j <;> norm_num [w]
  have heq := h 3 3 w ⟨hw0, by simp [Fin.sum_univ_three, w]; norm_num⟩
  have hmem : (3 / 4 : ℝ) ∈ allCorrelations w := ⟨![1, 0, -1], ![1, 0, -1],
    by simp [varLeft, meanLeft, Fin.sum_univ_three, w]; norm_num,
    by simp [varRight, meanRight, Fin.sum_univ_three, w]; norm_num,
    by simp [correlation, covariance, varLeft, varRight, meanLeft, meanRight, Fin.sum_univ_three, w]; norm_num⟩
  have hbdd : BddAbove (allCorrelations w) := ⟨1, by
    rintro _ ⟨f, g, hf, hg, rfl⟩
    have hq (r : ℝ) : 0 ≤ varLeft w f * (r * r) + (-2 * covariance w f g) * r + varRight w g := by
      have hs := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
        mul_nonneg (hw0 i j) (sq_nonneg (r * (f i - meanLeft w f) - (g j - meanRight w g)))
      simp only [varLeft, varRight, covariance, meanLeft, meanRight, Fin.sum_univ_three, w] at hs ⊢
      nlinarith only [hs]
    have hd := discrim_le_zero hq; unfold discrim at hd
    exact (div_le_one (Real.sqrt_pos.mpr (mul_pos hf hg))).mpr (Real.le_sqrt_of_sq_le (by nlinarith))⟩
  have hind : sSup (indicatorCorrelations w) ≤ 5 / 8 := Real.sSup_le (by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    have hsq : covariance w (indicator a) (indicator b) ^ 2 ≤
        (5 / 8) ^ 2 * (varLeft w (indicator a) * varRight w (indicator b)) := by
      simp only [covariance, varLeft, varRight, meanLeft, meanRight, Fin.sum_univ_three, w, indicator]
      cases a 0 <;> cases a 1 <;> cases a 2 <;> cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num
    rw [correlation, div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos ha hb)),
      show (5 / 8 : ℝ) * Real.sqrt (varLeft w (indicator a) * varRight w (indicator b)) =
        Real.sqrt ((5 / 8) ^ 2 * (varLeft w (indicator a) * varRight w (indicator b))) by
          symm; rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]]
    exact Real.le_sqrt_of_sq_le hsq) (by norm_num)
  linarith [le_csSup hbdd hmem]
