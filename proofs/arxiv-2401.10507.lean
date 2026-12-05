import OMAStatements.S_arxiv_2401_10507
import Mathlib

open OMA.S_arxiv_2401_10507

theorem OMA.solution : type_of% @OMA.S_arxiv_2401_10507.main := by
  intro n
  refine ⟨?_, ?_, ?_⟩
  · intro x
    have hden : (0 : ℝ) < 4 + ‖x‖ ^ 2 := by positivity
    have hden' : 4 + ‖x‖ ^ 2 ≠ 0 := hden.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [P, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      ring
    · refine ⟨4 / (4 + ‖x‖ ^ 2), by positivity, ?_, ?_⟩
      · rw [div_le_one hden]; nlinarith [sq_nonneg ‖x‖]
      · refine Prod.ext ?_ ?_
        · simp only [P]; field_simp; ring
        · simp [P]
    · intro h
      have h1 : (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2) = -1 := congrArg Prod.fst h
      rw [div_eq_iff hden'] at h1
      linarith
    · intro s hs hne
      simp only [smul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hs
      have hfact : s * (s * (4 + ‖x‖ ^ 2) - 4) = 0 := by linarith
      rcases mul_eq_zero.mp hfact with rfl | hs_eq
      · exfalso; apply hne; simp
      · have hs' : s = 4 / (4 + ‖x‖ ^ 2) := eq_div_of_mul_eq hden' (by linarith)
        subst hs'
        refine Prod.ext ?_ ?_
        · simp only [P]; field_simp; ring
        · simp [P]
    · simp only [sigma, P, smul_smul]
      have h1p : 1 + (4 - ‖x‖ ^ 2) / (4 + ‖x‖ ^ 2) = 8 / (4 + ‖x‖ ^ 2) := by
        field_simp; ring
      rw [h1p]
      have hmul : 2 / (8 / (4 + ‖x‖ ^ 2)) * (4 / (4 + ‖x‖ ^ 2)) = 1 := by
        field_simp; ring
      rw [hmul, one_smul]
  · intro y hy hne
    have h1y : 1 + y.1 ≠ 0 := by
      intro h0
      have hy1 : y.1 = -1 := by linarith
      have hy2n : ‖y.2‖ ^ 2 = 0 := by nlinarith [hy, hy1]
      have hy2 : y.2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hy2n)
      exact hne (Prod.ext hy1 hy2)
    refine ⟨?_, ?_⟩
    · refine ⟨2 / (1 + y.1), Prod.ext ?_ ?_⟩
      · field_simp; ring
      · simp [sigma]
    · have hnorm : ‖sigma n y‖ ^ 2 = 4 * (1 - y.1) / (1 + y.1) := by
        simp only [sigma, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hy2 : ‖y.2‖ ^ 2 = 1 - y.1 ^ 2 := by linarith
        rw [hy2]
        field_simp
        ring
      have h4p : 4 + ‖sigma n y‖ ^ 2 = 8 / (1 + y.1) := by
        rw [hnorm]; field_simp; ring
      have h4m : 4 - ‖sigma n y‖ ^ 2 = 8 * y.1 / (1 + y.1) := by
        rw [hnorm]; field_simp; ring
      refine Prod.ext ?_ ?_
      · simp only [P, h4p, h4m]; field_simp
      · simp only [P, h4p]
        simp only [sigma, smul_smul]
        have hmul : 4 / (8 / (1 + y.1)) * (2 / (1 + y.1)) = 1 := by
          field_simp; ring
        rw [hmul, one_smul]
  · intro x t ht1 _ht2
    have hden : (0 : ℝ) < 4 + ‖x‖ ^ 2 := by positivity
    have h1t : (0 : ℝ) < 1 + t := by linarith
    simp only [P]
    rw [div_le_iff₀ hden, div_le_iff₀ h1t]
    constructor <;> intro h <;> linarith
