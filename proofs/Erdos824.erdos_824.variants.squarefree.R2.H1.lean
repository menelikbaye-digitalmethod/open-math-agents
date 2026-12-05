import OMAReductions.R_Erdos824_erdos_824_variants_squarefree_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos824_erdos_824_variants_squarefree_R2.H1 := by
  intro hcore ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hkR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hkε : 1 / ((m + 1 : ℕ) : ℝ) ≤ ε := by
    rw [div_le_iff₀ hkR]
    have := (div_lt_iff₀ hε).mp hm
    push_cast; nlinarith
  filter_upwards [hcore (m + 1) (Nat.succ_pos m), eventually_ge_atTop 1] with x hb hx
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hxp : (0 : ℝ) < x := by linarith
  set a : ℝ := 2 - 1 / ((m + 1 : ℕ) : ℝ) with ha
  have e : ((x : ℝ) ^ a) ^ (m + 1) * (x : ℝ) = (x : ℝ) ^ (2 * (m + 1)) := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ a), ← Real.rpow_mul hxp.le]
    nth_rewrite 2 [← Real.rpow_one (x : ℝ)]
    rw [← Real.rpow_add hxp, ← Real.rpow_natCast (x : ℝ) (2 * (m + 1))]
    congr 1
    rw [ha]; push_cast; field_simp; try ring
  have hb' : (x : ℝ) ^ (2 * (m + 1)) < (Erdos824.hSquarefree x : ℝ) ^ (m + 1) * x := by
    exact_mod_cast hb
  have hroot : (x : ℝ) ^ a < (Erdos824.hSquarefree x : ℝ) := by
    by_contra hle
    push_neg at hle
    have h2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle (m + 1)
    have h3 := mul_le_mul_of_nonneg_right h2 hxp.le
    rw [e] at h3
    linarith
  have hmono : (x : ℝ) ^ (2 - ε) ≤ (x : ℝ) ^ a :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by rw [ha]; linarith)
  linarith
