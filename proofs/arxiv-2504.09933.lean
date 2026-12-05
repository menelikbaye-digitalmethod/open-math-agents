import OMAStatements.S_arxiv_2504_09933

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_09933.main := by
  intro d N a p q x hq hroot hx hp H M
  let B : ℤ := ∑ i : Fin (d + 1), a i * p ^ i.val * q ^ (d - i.val)
  have hid (i : Fin (d + 1)) : i.val + (d - i.val) = d := by
    have := i.isLt
    omega
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  have hBq : (B : ℚ) = (q : ℚ) ^ d * ∑ i : Fin (d + 1), (a i : ℚ) *
      ((p : ℚ) / q) ^ i.val := by
    push_cast [B]
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have he : (q : ℚ) ^ d = (q : ℚ) ^ i.val * (q : ℚ) ^ (d - i.val) := by
      rw [← pow_add, hid i]
    rw [div_pow, he]
    field_simp
  have hB : B ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hBq
    exact (mul_ne_zero (pow_ne_zero _ hq') (hroot ((p : ℚ) / q))) hBq.symm
  have hmod : (B : ZMod (2 ^ N)) = 0 := by
    have he : (B : ZMod (2 ^ N)) =
        (q : ZMod (2 ^ N)) ^ d * ∑ i : Fin (d + 1), (a i : ZMod (2 ^ N)) * x ^ i.val := by
      push_cast [B]
      rw [mul_sum]
      apply sum_congr rfl
      intro i _
      have he : (q : ZMod (2 ^ N)) ^ d =
          (q : ZMod (2 ^ N)) ^ i.val * (q : ZMod (2 ^ N)) ^ (d - i.val) := by
        rw [← pow_add, hid i]
      rw [← hp, mul_pow, he]
      ring
    rw [he, hx, mul_zero]
  have hdvd : (2 : ℤ) ^ N ∣ B := by
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd B (2 ^ N)).mp hmod
  have hL : (2 : ℤ) ^ N ≤ |B| := by
    have h := Int.natAbs_le_of_dvd_ne_zero hdvd hB
    have he : ((2 : ℤ) ^ N).natAbs = 2 ^ N := by simp [Int.natAbs_pow]
    rw [he] at h
    have h' : ((2 ^ N : ℕ) : ℤ) ≤ (B.natAbs : ℤ) := Nat.cast_le.mpr h
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Int.natCast_natAbs] using h'
  have hM : 0 < M := (abs_pos.mpr hq.ne').trans_le (le_max_right _ _)
  have hU : |B| ≤ H * M ^ d := by
    calc
      |B| ≤ ∑ i : Fin (d + 1), |a i * p ^ i.val * q ^ (d - i.val)| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (d + 1), |a i| * M ^ d := by
        apply sum_le_sum
        intro i _
        have hpM : |p| ^ i.val ≤ M ^ i.val :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) _
        have hqM : |q| ^ (d - i.val) ≤ M ^ (d - i.val) :=
          pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _
        have hm := mul_le_mul hpM hqM (by positivity) (by positivity)
        rw [← pow_add, hid i] at hm
        rw [abs_mul, abs_mul, abs_pow, abs_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
      _ = _ := (sum_mul ..).symm
  have hbound := hL.trans hU
  refine ⟨hbound, ?_⟩
  have hR : (2 : ℝ) ^ N ≤ (H : ℝ) * (M : ℝ) ^ d := by exact_mod_cast hbound
  have hM' : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hH' : (0 : ℝ) < (H : ℝ) :=
    pos_of_mul_pos_left ((by positivity : 0 < (2 : ℝ) ^ N).trans_le hR) (by positivity)
  have hlog := (Real.log_le_log_iff (by positivity)
    (mul_pos hH' (pow_pos hM' _))).2 hR
  simpa only [Real.log_pow, Real.log_mul hH'.ne' (pow_ne_zero _ hM'.ne')] using hlog
