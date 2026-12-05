import OMAReductions.R_oeis_a391118_R1

open OMA.S_oeis_a391118

theorem OMA.solution : OMA.R_oeis_a391118_R1.H1 := by
  rintro ⟨C, hC⟩
  refine ⟨(C : ℝ), fun n hn b hb hex => ?_⟩
  obtain ⟨b', hb', hlt, hle⟩ := hC n hn b hb hex
  refine ⟨b', hb', hlt, ?_⟩
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    have h1 := Real.log_three_gt_d9
    have h2 : (1 : ℝ) < 1.0986122885 := by norm_num
    linarith
  have hn0 : n ≠ 0 := by omega
  have hpow : 3 ^ Nat.log 3 n ≤ n := Nat.pow_log_le_self 3 hn0
  have hpowR : (3 : ℝ) ^ Nat.log 3 n ≤ (n : ℝ) := by exact_mod_cast hpow
  have hlog : Real.log ((3 : ℝ) ^ Nat.log 3 n) ≤ Real.log n :=
    Real.log_le_log (by positivity) hpowR
  rw [Real.log_pow] at hlog
  have hk : (Nat.log 3 n : ℝ) ≤ Real.log n := by
    have h0 : (0 : ℝ) ≤ (Nat.log 3 n : ℝ) := Nat.cast_nonneg _
    nlinarith
  rw [Real.rpow_natCast]
  calc ((b' - b : ℕ) : ℝ) ≤ ((Nat.log 3 n ^ C : ℕ) : ℝ) := Nat.cast_le.mpr hle
    _ = (Nat.log 3 n : ℝ) ^ C := Nat.cast_pow _ _
    _ ≤ Real.log n ^ C := pow_le_pow_left₀ (Nat.cast_nonneg _) hk C
