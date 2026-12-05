import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2
import Mathlib.Analysis.Complex.ExponentialBounds

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R2_H2_R3_H1_R2_H2_R1_H2_R2.H1 := by
  intro N s C B hC hB hs hsN h
  have hsR : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hsNR : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hsR hsNR
  have hratio : (1 : ℝ) ≤ (N : ℝ) / (s : ℝ) := by
    rw [le_div_iff₀ hsR]; linarith
  have hL : 0 ≤ Real.log ((N : ℝ) / (s : ℝ)) := Real.log_nonneg hratio
  have hX2 : (2 : ℝ) ≤ 2 + Real.log ((N : ℝ) / (s : ℝ)) := by linarith
  have hXB : 2 + Real.log ((N : ℝ) / (s : ℝ)) ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B :=
    le_self_pow₀ (by linarith) (by omega)
  have hXB2 : (2 : ℝ) ≤ (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := le_trans hX2 hXB
  have h4 : (4 : ℝ) ≤ C * (2 + Real.log ((N : ℝ) / (s : ℝ))) ^ B := by
    have hm := mul_le_mul hC hXB2 (by norm_num) (by linarith)
    linarith
  have hlog : (4 : ℝ) ≤ Real.log (N : ℝ) := le_trans h4 h
  have hexpN : Real.exp 4 ≤ (N : ℝ) := by
    have hh := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log hNpos] at hh
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by
    rw [← Real.exp_add]; norm_num
  have hd9 := Real.exp_one_gt_d9
  have hb2 : (369 / 50 : ℝ) < Real.exp 2 := by
    rw [he2]; nlinarith
  have hb4 : (54 : ℝ) < Real.exp 4 := by
    rw [he4]; nlinarith
  have hN54R : (54 : ℝ) < (N : ℝ) := lt_of_lt_of_le hb4 hexpN
  have hN54 : 54 < N := by exact_mod_cast hN54R
  refine ⟨by omega, ?_⟩
  obtain ⟨M, hMdef⟩ : ∃ M, M = N / 3 := ⟨_, rfl⟩
  rw [← hMdef]
  have hM : N ≤ 3 * M + 2 := by omega
  have hM18 : 18 ≤ M := by omega
  have hMR : (N : ℝ) ≤ 3 * (M : ℝ) + 2 := by exact_mod_cast hM
  have hM18R : (18 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM18
  have hMpos : (0 : ℝ) < (M : ℝ) := by linarith
  have hprod : (M : ℝ) * 54 ≤ (M : ℝ) * Real.exp 4 :=
    mul_le_mul_of_nonneg_left hb4.le hMpos.le
  have hNle : (N : ℝ) ≤ Real.exp 4 * (M : ℝ) := by nlinarith
  have hlogle : Real.log (N : ℝ) ≤ Real.log (Real.exp 4 * (M : ℝ)) :=
    Real.log_le_log hNpos hNle
  rw [Real.log_mul (Real.exp_pos 4).ne' hMpos.ne', Real.log_exp] at hlogle
  linarith
