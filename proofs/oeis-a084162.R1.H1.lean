import OMAReductions.R_oeis_a084162_R1

-- Step oeis-a084162.R1.H1: hypothesis H1 of reduction oeis-a084162.R1

/-! 3^(Nat.log 3 x) <= x and log 3 > 1 give Nat.log 3 x <= log x; the hypothesis excludes Nat.log 3 x = 0; square the bound. -/

theorem OMA.solution : OMA.R_oeis_a084162_R1.H1 := by
  rintro ⟨h1, h2⟩
  refine ⟨?_, h2⟩
  intro n
  have hb := h1 n
  set x := OMA.S_oeis_a084162.endPrime n with hx
  set k := Nat.log 3 x with hk
  have hk0 : k ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp at hb
  have hx0 : x ≠ 0 := by
    intro h0
    apply hk0
    rw [hk, h0, Nat.log_zero_right]
  have hpow : 3 ^ k ≤ x := Nat.pow_log_le_self 3 hx0
  have hpowR : ((3:ℝ) ^ k) ≤ (x : ℝ) := by exact_mod_cast hpow
  have hlog3 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have hlx : (k : ℝ) * Real.log 3 ≤ Real.log x := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpowR
  have hkn : (0:ℝ) ≤ k := Nat.cast_nonneg _
  have hkl : (k : ℝ) ≤ Real.log x := by nlinarith
  have hsq : (k : ℝ) ^ 2 ≤ Real.log x ^ 2 := by nlinarith
  have hbR : (OMA.S_oeis_a084162.a n : ℝ) < 2 * (k : ℝ) ^ 2 := by exact_mod_cast hb
  linarith
