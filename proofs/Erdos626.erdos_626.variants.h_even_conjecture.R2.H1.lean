import OMAReductions.R_Erdos626_erdos_626_variants_h_even_conjecture_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2.H1 := by
  intro hcore m hme hm2 ε hε
  obtain ⟨q, hq⟩ := exists_nat_gt (1 / ε)
  have hjR : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hkε : 1 / ((q + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hjR]
    have := (div_lt_iff₀ hε).mp hq
    push_cast; nlinarith
  filter_upwards [hcore m hme hm2 (q + 1) (Nat.succ_pos q), eventually_ge_atTop 1] with n hb hn
  obtain ⟨hlo, hhi⟩ := hb
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hH0 : (0 : ℝ) ≤ (Erdos626.h m n : ℝ) := Nat.cast_nonneg _
  set a : ℝ := 2 / ((m : ℝ) + 2) - 1 / ((q + 1 : ℕ) : ℝ) with ha
  set b : ℝ := 2 / (m : ℝ) + 1 / ((q + 1 : ℕ) : ℝ) with hb
  have ea : ((n : ℝ) ^ a) ^ ((q + 1) * (m + 2)) * (n : ℝ) ^ (m + 2) = (n : ℝ) ^ (2 * (q + 1)) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ a), ← Real.rpow_mul hnp.le,
      ← Real.rpow_natCast (n : ℝ) (m + 2), ← Real.rpow_add hnp,
      ← Real.rpow_natCast (n : ℝ) (2 * (q + 1))]
    congr 1
    rw [ha]; push_cast; field_simp; try ring
  have eb : ((n : ℝ) ^ b) ^ ((q + 1) * m) = (n : ℝ) ^ (2 * (q + 1) + m) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ b), ← Real.rpow_mul hnp.le,
      ← Real.rpow_natCast (n : ℝ) (2 * (q + 1) + m)]
    congr 1
    rw [hb]; push_cast; field_simp; try ring
  have hlo' : (n : ℝ) ^ (2 * (q + 1)) ≤
      (Erdos626.h m n : ℝ) ^ ((q + 1) * (m + 2)) * (n : ℝ) ^ (m + 2) := by exact_mod_cast hlo
  have hhi' : (Erdos626.h m n : ℝ) ^ ((q + 1) * m) ≤ (n : ℝ) ^ (2 * (q + 1) + m) := by
    exact_mod_cast hhi
  have hpos2 : (0 : ℝ) < (n : ℝ) ^ (m + 2) := by positivity
  have hrootlo : (n : ℝ) ^ a ≤ (Erdos626.h m n : ℝ) := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt hH0 (by positivity : (q + 1) * (m + 2) ≠ 0)
    have h3 := mul_lt_mul_of_pos_right h2 hpos2
    rw [ea] at h3
    linarith
  have hroothi : (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ b := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hnp.le _) (by positivity : (q + 1) * m ≠ 0)
    rw [eb] at h2
    linarith
  refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [ha]; linarith)) hrootlo,
    le_trans hroothi (Real.rpow_le_rpow_of_exponent_le hn1 (by rw [hb]; linarith))⟩
