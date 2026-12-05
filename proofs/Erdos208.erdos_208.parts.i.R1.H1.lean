import OMAReductions.R_Erdos208_erdos_208_parts_i_R1

open Filter Real Erdos208.erdos208 in
theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R1.H1 := by
  intro h ε hε
  have hm : StrictMono s :=
    Nat.nth_strictMono (Nat.infinite_setOfPred_prime.mono fun _ hp => (Nat.Prime.prime hp).squarefree)
  set k := ⌈ε⁻¹⌉₊ + 1
  obtain ⟨N, hN⟩ := h k (Nat.le_add_left 1 _)
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (N + 1)] with n hn
  have hsn : n ≤ s n := hm.id_le n
  obtain ⟨y, hxy, hy, hpow⟩ := hN (s n) (by omega)
  have hle : s (n + 1) ≤ y := not_lt.1 fun h => not_lt.2 (Nat.le_nth_of_lt_nth_succ h hy) hxy
  have hmono := hm.monotone n.le_succ
  have h0 : (0 : ℝ) ≤ ↑(s (n + 1) - s n) := Nat.cast_nonneg _
  rw [one_mul, ← Nat.cast_sub hmono, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity)]
  calc (↑(s (n + 1) - s n) : ℝ) = ((↑(s (n + 1) - s n) : ℝ) ^ k) ^ (k : ℝ)⁻¹ :=
        (Real.pow_rpow_inv_natCast h0 (Nat.succ_ne_zero _)).symm
    _ ≤ (s n : ℝ) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (by positivity)
          (by exact_mod_cast (Nat.pow_le_pow_left (by omega) k).trans hpow) (by positivity)
    _ ≤ (s n : ℝ) ^ ε :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ s n by omega))
          (inv_le_of_inv_le₀ hε (by have := Nat.le_ceil ε⁻¹; push_cast [k]; linarith))
