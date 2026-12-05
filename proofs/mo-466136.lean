import OMAStatements.S_mo_466136
import Mathlib.Tactic

open OMA.S_mo_466136

theorem OMA.solution : type_of% @OMA.S_mo_466136.main := by
  intro n hn
  have card : Fintype.card (Vertex n) = 2 ^ n := by simp [Vertex, ZMod.card]
  have big : 4 ≤ (2 : ℝ) ^ n := by
    calc 4 = (2 : ℝ) ^ 2 := by norm_num
         _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  have sum : (∑ v : Vertex n, (radius v : ℝ)) = 2 ^ n - 1 := by
    calc
      _ = ∑ v : Vertex n, (1 - if v = 0 then 1 else 0 : ℝ) := by
        apply Finset.sum_congr rfl
        intro v _
        by_cases hv : v = 0 <;> simp [radius, hv]
      _ = _ := by simp [Finset.sum_sub_distrib, card]
  have mean : meanRadius n = (2 ^ n - 1) / 2 ^ n := by simp [meanRadius, sum, card]
  have lo : 0 ≤ meanRadius n := by rw [mean]; exact div_nonneg (by linarith) pos.le
  have hi : meanRadius n < 1 := by rw [mean, div_lt_one pos]; linarith
  have level : (Finset.univ.filter fun v : Vertex n => (radius v : ℝ) ≤ meanRadius n) = {0} := by
    ext v
    by_cases hv : v = 0 <;> simp [radius, hv, lo, not_le.mpr hi]
  have cdf : cdfAtMean n = 1 / (2 : ℝ) ^ n := by simp [cdfAtMean, level, card]
  refine ⟨cdf, ?_⟩
  rw [cdf]
  have h := (div_le_div_iff_of_pos_right pos).mpr (show (1 : ℝ) ≤ (2 : ℝ)^n / 4 by linarith)
  field_simp at h ⊢
  nlinarith
