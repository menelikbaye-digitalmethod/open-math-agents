import OMAReductions.R_oeis_a401168_R1
import Mathlib

open OMA.S_oeis_a401168

-- Step oeis-a401168.R1.H1: membership of the conjectured least denominator count.
-- Credit: @Ciphore

theorem OMA.solution : OMA.R_oeis_a401168_R1.H1 := by
  intro n hn
  let u : ℝ := 2 * (n : ℝ) * (n + 1)
  let A : ℝ := 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 / 2
  let L : ℝ := Real.log (2 + Real.sqrt 3)
  let k : ℕ := ⌊L * A⌋₊ + 1
  change 2 * x n ^ k / (1 + x n ^ (2 * k)) < 1 / 2
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hu : 0 < u := by positivity
  have hAeq : A = u + 1 / 2 := by
    simp [A, u]
    ring
  have hA : 0 < A := by positivity
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hL : 0 < L := by
    apply Real.log_pos
    nlinarith [Real.sqrt_nonneg 3]
  have hpade0 := Real.lt_log_one_add_of_pos (one_div_pos.mpr hu)
  have hpade : 1 / (u + 1 / 2 : ℝ) < Real.log (1 + 1 / u) := by
    convert hpade0 using 1
    field_simp [hu.ne']
    ring
  have hl_def : -Real.log (x n) = Real.log (1 + 1 / u) := by
    rw [← Real.log_inv]
    congr 1
    simp [x, u]
    field_simp [hu.ne']
  have hl_pos : 0 < Real.log (1 + 1 / u) := by
    apply Real.log_pos
    have : 0 < 1 / u := one_div_pos.mpr hu
    linarith
  have hAl : 1 < A * Real.log (1 + 1 / u) := by
    rw [hAeq]
    have hup : 0 < u + 1 / 2 := by positivity
    have hmul := mul_lt_mul_of_pos_left hpade hup
    field_simp [hup.ne'] at hmul
    have hlogeq : Real.log ((u + 1) / u) = Real.log (1 + 1 / u) := by
      congr 1
      field_simp [hu.ne']
    rw [hlogeq] at hmul
    nlinarith
  have hkR : L * A < (k : ℝ) := by
    have h := Nat.lt_floor_add_one (L * A)
    change L * A < (⌊L * A⌋₊ + 1 : ℝ) at h
    have hkdef : (k : ℝ) = ⌊L * A⌋₊ + 1 := by simp [k]
    rw [hkdef]
    exact h
  have hkl : L < (k : ℝ) * Real.log (1 + 1 / u) := by
    have hmul := mul_lt_mul_of_pos_right hkR hl_pos
    nlinarith
  have hxpos : 0 < x n := by
    simp [x, u]
    positivity
  have hxlt1 : x n < 1 := by
    simp [x, u]
    have hden : 0 < u + 1 := by positivity
    rw [div_lt_one hden]
    linarith
  have hrootpos : 0 < (2 - Real.sqrt 3 : ℝ) := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3, sq_nonneg (Real.sqrt 3 - 2)]
  have hrootmul : (2 + Real.sqrt 3) * (2 - Real.sqrt 3) = (1 : ℝ) := by
    have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    ring_nf
    nlinarith
  have hlogroot : Real.log (2 - Real.sqrt 3) = -L := by
    have hinv : (2 - Real.sqrt 3 : ℝ) = (2 + Real.sqrt 3)⁻¹ := by
      exact (inv_eq_of_mul_eq_one_right hrootmul).symm
    rw [hinv, Real.log_inv]
  have hklog : (k : ℝ) * Real.log (x n) < Real.log (2 - Real.sqrt 3) := by
    rw [hlogroot]
    have hxlogeq : Real.log (x n) = -Real.log (1 + 1 / u) := by linarith
    rw [hxlogeq]
    linarith
  have htlog : Real.log ((x n) ^ k) < Real.log (2 - Real.sqrt 3) := by
    rw [Real.log_pow]
    exact hklog
  have htpos : 0 < (x n) ^ k := pow_pos hxpos k
  have htlt : (x n) ^ k < 2 - Real.sqrt 3 := by
    exact (Real.log_lt_log_iff htpos hrootpos).mp htlog
  have hpow : (x n) ^ (2 * k) = ((x n) ^ k) ^ 2 := by
    calc (x n) ^ (2 * k) = (x n) ^ (k * 2) := by rw [mul_comm]
      _ = ((x n) ^ k) ^ 2 := by rw [pow_mul]
  rw [hpow]
  let t : ℝ := (x n) ^ k
  change 2 * t / (1 + t ^ 2) < 1 / 2
  have htlt' : t < 2 - Real.sqrt 3 := htlt
  have htpos' : 0 < t := htpos
  have hdenpos : 0 < 1 + t ^ 2 := by positivity
  rw [div_lt_iff₀ hdenpos]
  have hc : 0 < (2 - Real.sqrt 3) - t := sub_pos.mpr htlt'
  have hcd : (2 - Real.sqrt 3) < 2 + Real.sqrt 3 := by nlinarith [Real.sqrt_pos.2 (show (0:ℝ) < 3 by norm_num)]
  have hd : 0 < (2 + Real.sqrt 3) - t := by linarith
  have hprod : 0 < ((2 - Real.sqrt 3) - t) * ((2 + Real.sqrt 3) - t) := mul_pos hc hd
  have hsq : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq : 0 < t ^ 2 - 4 * t + 1 := by
    nlinarith
  nlinarith

