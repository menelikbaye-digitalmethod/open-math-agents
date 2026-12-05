import OMAReductions.R_Erdos44_erdos_44_R1_H2_R1
import Mathlib

/-!
# Erdos44.erdos_44.R1.H2.R1.H1: squared bounds give any real loss parameter

Pick m with 1/m < δ. From (m-1)^2 M ≤ (m |S|)^2 get (m-1) √M ≤ m |S|, so
(1 - δ) √M ≤ (1 - 1/m) √M ≤ |S|.
-/

theorem OMA.solution : OMA.R_Erdos44_erdos_44_R1_H2_R1.H1 := by
  intro P hP δ hδ L
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  have hm0 : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by
    have : 0 < m := by exact_mod_cast hm0
    omega
  have hmδ : 1 / (m : ℝ) < δ := by
    rw [div_lt_iff₀ hm0]
    rw [div_lt_iff₀ hδ] at hm
    linarith
  obtain ⟨M, hML, S, hPS, hb⟩ := hP m hm1 L
  refine ⟨M, hML, S, hPS, ?_⟩
  have hR : (((m : ℝ) - 1) * Real.sqrt M) ^ 2 ≤ ((m : ℝ) * S.card) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : (((m - 1 : ℕ) : ℝ)) ^ 2 * (M : ℝ) ≤ ((m : ℝ) * S.card) ^ 2 := by exact_mod_cast hb
    rwa [Nat.cast_sub hm1, Nat.cast_one] at this
  have hs : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have ha : 0 ≤ ((m : ℝ) - 1) * Real.sqrt M := by
    have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    exact mul_nonneg (by linarith) hs
  have hb' : 0 ≤ (m : ℝ) * S.card := by positivity
  have hle : ((m : ℝ) - 1) * Real.sqrt M ≤ (m : ℝ) * S.card := by
    nlinarith
  have h1 : (1 - δ) * Real.sqrt M ≤ (1 - 1 / (m : ℝ)) * Real.sqrt M :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  have h2 : (1 - 1 / (m : ℝ)) * Real.sqrt M = (((m : ℝ) - 1) * Real.sqrt M) / m := by
    field_simp
  have h3 : (((m : ℝ) - 1) * Real.sqrt M) / m ≤ S.card := by
    rw [div_le_iff₀ hm0]
    linarith
  linarith
