import OMAReductions.R_Erdos572_erdos_572_R2

-- Step: Erdos572.erdos_572.R2.H1
-- Credit: @markgoho

/-!
# Proof of `Erdos572.erdos_572.R2.H1`

Bridges the integer `k`-th power bound `n^(k+1) ≤ C^k * ex(n, C_{2k})^k` to the real
lower bound `(1 / C) * n^(1 + 1 / k) ≤ ex(n, C_{2k})` by monotonicity of the `k`-th power.
-/

open Filter

theorem OMA.solution : OMA.R_Erdos572_erdos_572_R2.H1 := by
  intro hcore k hk
  obtain ⟨C, N, hC, hN⟩ := hcore k hk
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hk0 : k ≠ 0 := by omega
  have hkr0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
  refine ⟨(C : ℝ)⁻¹, inv_pos.mpr hCpos, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  set E := SimpleGraph.extremalNumber n (SimpleGraph.cycleGraph (2 * k))
  have hnat : ((n ^ (k + 1) : ℕ) : ℝ) ≤ ((C ^ k * E ^ k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (hN n hn)
  have hpow : ((n : ℝ) ^ (1 + 1 / (k : ℝ))) ^ k ≤ ((C : ℝ) * (E : ℝ)) ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : (1 + 1 / (k : ℝ)) * (k : ℝ) = ((k + 1 : ℕ) : ℝ) := by
      push_cast
      field_simp [hkr0]
    rw [hexp, Real.rpow_natCast, mul_pow]
    simpa [Nat.cast_pow, Nat.cast_mul] using hnat
  have hle : (n : ℝ) ^ (1 + 1 / (k : ℝ)) ≤ (C : ℝ) * (E : ℝ) :=
    le_of_pow_le_pow_left₀ hk0 (mul_nonneg hCpos.le (Nat.cast_nonneg E)) hpow
  rw [inv_mul_le_iff₀ hCpos]
  exact hle
