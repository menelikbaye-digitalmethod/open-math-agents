import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R2

open Asymptotics Filter

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R2.H1 := by
  intro hcore ε hε k hk
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  set j : ℕ := m + 1
  have hj_pos : 0 < j := Nat.succ_pos m
  have hj_le : (1 : ℝ) / (j : ℝ) ≤ ε := by
    have : ((j : ℕ) : ℝ) = (m : ℝ) + 1 := by simp [j]
    rw [this]
    exact hm.le
  obtain ⟨C, N, hCN⟩ := hcore k hk j hj_pos
  rw [isBigO_iff]
  refine ⟨(C : ℝ), eventually_atTop.mpr ⟨max N 1, fun x hx => ?_⟩⟩
  have hxN : N ≤ x := le_trans (le_max_left N 1) hx
  have hx1 : 1 ≤ x := le_trans (le_max_right N 1) hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hboundN := hCN x hxN
  have hboundR : (x : ℝ) ^ (3 * j) ≤
      ((C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) ^ (j * k) * (x : ℝ) ^ k := by
    have hR : ((x ^ (3 * j) : ℕ) : ℝ) ≤
        ((C ^ (j * k) * Erdos325.cardIsSumThreePowerBelow k x ^ (j * k) * x ^ k : ℕ) : ℝ) := by
      exact_mod_cast hboundN
    simpa [mul_pow] using hR
  have hexp_eq : ((3 / (k : ℝ) - 1 / (j : ℝ)) * ((j * k : ℕ) : ℝ)) + (k : ℝ) = (3 * j : ℕ) := by
    have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
    push_cast
    field_simp [hk0, hj0]
    ring
  have hpow_eq : ((x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ))) ^ (j * k) * (x : ℝ) ^ k = (x : ℝ) ^ (3 * j) := by
    rw [← Real.rpow_natCast ((x : ℝ) ^ _) (j * k), ← Real.rpow_mul hx_pos.le,
      ← Real.rpow_natCast (x : ℝ) k, ← Real.rpow_add hx_pos, hexp_eq, Real.rpow_natCast]
  have hpow_le : ((x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ))) ^ (j * k) ≤
      ((C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) ^ (j * k) := by
    have hxk_pos : (0 : ℝ) < (x : ℝ) ^ k := pow_pos hx_pos k
    exact le_of_mul_le_mul_right (by linarith [hpow_eq, hboundR]) hxk_pos
  have hjk_ne : j * k ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hle_j : (x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ)) ≤
      (C : ℝ) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) :=
    le_of_pow_le_pow_left₀ hjk_ne (by positivity) hpow_le
  have hle_eps : (x : ℝ) ^ ((3 / (k : ℝ)) - ε) ≤ (x : ℝ) ^ ((3 / (k : ℝ)) - 1 / (j : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _),
    Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact le_trans hle_eps hle_j
