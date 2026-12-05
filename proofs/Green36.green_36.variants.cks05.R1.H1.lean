import OMAReductions.R_Green36_green_36_variants_cks05_R1
import Mathlib

open Filter

theorem pb_lower (n X ε : ℝ) (j : ℕ) (hj : 0 < j) (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hjε : 1 / (j : ℝ) ≤ ε) (h : n ^ (2 * j) ≤ X ^ j * n) : n ^ (2 - ε) ≤ X := by
  have hnp : 0 < n := by linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  set a : ℝ := 2 - 1 / (j : ℝ) with ha
  have e : (n ^ a) ^ j * n = n ^ (2 * j) := by
    rw [← Real.rpow_natCast (n ^ a), ← Real.rpow_mul hnp.le]
    nth_rewrite 2 [← Real.rpow_one n]
    rw [← Real.rpow_add hnp, ← Real.rpow_natCast n (2 * j)]
    congr 1
    rw [ha]; push_cast; field_simp; try ring
  have hroot : n ^ a ≤ X := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt hX (by omega : j ≠ 0)
    have h3 := mul_lt_mul_of_pos_right h2 hnp
    rw [e] at h3
    linarith
  exact le_trans (Real.rpow_le_rpow_of_exponent_le hn (by rw [ha]; linarith)) hroot

theorem pb_upper (n X ε : ℝ) (j : ℕ) (hj : 0 < j) (hn : 1 ≤ n) (hX : 0 ≤ X)
    (hjε : 1 / (j : ℝ) ≤ ε) (h : X ^ j ≤ n ^ (2 * j + 1)) : X ≤ n ^ (2 + ε) := by
  have hnp : 0 < n := by linarith
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj
  set b : ℝ := 2 + 1 / (j : ℝ) with hb
  have e : (n ^ b) ^ j = n ^ (2 * j + 1) := by
    rw [← Real.rpow_natCast (n ^ b), ← Real.rpow_mul hnp.le, ← Real.rpow_natCast n (2 * j + 1)]
    congr 1
    rw [hb]; push_cast; field_simp; try ring
  have hroot : X ≤ n ^ b := by
    by_contra hlt
    push_neg at hlt
    have h2 := pow_lt_pow_left₀ hlt (Real.rpow_nonneg hnp.le _) (by omega : j ≠ 0)
    rw [e] at h2
    linarith
  exact le_trans hroot (Real.rpow_le_rpow_of_exponent_le hn (by rw [hb]; linarith))

theorem OMA.solution : OMA.R_Green36_green_36_variants_cks05_R1.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hjR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hjR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  refine ((hcore (m + 1) (Nat.succ_pos m)).and_eventually (eventually_ge_atTop 1)).mono ?_
  rintro n ⟨⟨H, hG, hF, A, B, h1, h2, h3, hP⟩, hn⟩
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨H, hG, hF, A, B, ?_, ?_, ?_, hP⟩
  · exact pb_lower _ _ ε (m + 1) (Nat.succ_pos m) hn1 (Nat.cast_nonneg _) hkε (by exact_mod_cast h1)
  · exact pb_upper _ _ ε (m + 1) (Nat.succ_pos m) hn1 (Nat.cast_nonneg _) hkε (by exact_mod_cast h2)
  · intro i
    exact pb_lower _ _ ε (m + 1) (Nat.succ_pos m) hn1 (by positivity) hkε (by exact_mod_cast h3 i)
