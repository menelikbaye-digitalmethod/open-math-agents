import OMAReductions.R_oeis_a359930_R1

-- Step oeis-a359930.R1.H1: hypothesis H1 of reduction oeis-a359930.R1

/-! If the root inequality failed, raising both sides to the power n(n+1) would give P(n)^(n+1) <= P(n+1)^n, contradicting the hypothesis. -/

theorem OMA.solution : OMA.R_oeis_a359930_R1.H1 := by
  intro h n hn
  have key := h n hn
  set x := OMA.S_oeis_a359930.P (n + 1)
  set y := OMA.S_oeis_a359930.P n
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  have e1 : (1 / ((n : ℝ) + 1)) = ((n + 1 : ℕ) : ℝ)⁻¹ := by
    push_cast
    rw [one_div]
  have e2 : (1 / (n : ℝ)) = ((n : ℕ) : ℝ)⁻¹ := by rw [one_div]
  rw [e1, e2]
  have ha : ((x : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)) ^ (n + 1) = x :=
    Real.rpow_inv_natCast_pow hx (by omega)
  have hb : ((y : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)) ^ n = y :=
    Real.rpow_inv_natCast_pow hy (by omega)
  have ha0 : 0 ≤ (x : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hx _
  have hb0 : 0 ≤ (y : ℝ) ^ (((n : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hy _
  by_contra hc
  push Not at hc
  have hpow := pow_le_pow_left₀ hb0 hc (n * (n + 1))
  rw [pow_mul ((y : ℝ) ^ (((n : ℕ) : ℝ)⁻¹)), pow_mul' ((x : ℝ) ^ (((n + 1 : ℕ) : ℝ)⁻¹)),
    hb, ha] at hpow
  have keyR : (x : ℝ) ^ n < (y : ℝ) ^ (n + 1) := by exact_mod_cast key
  linarith
