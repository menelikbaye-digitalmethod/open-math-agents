import OMAReductions.R_Erdos564_erdos_564_R3

open Filter Combinatorics

theorem OMA.solution : OMA.R_Erdos564_erdos_564_R3.H1 := by
  rintro ⟨c, hc, N, hN⟩
  refine ⟨1 / (2 * (c : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max N c)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hnc : c ≤ n := le_trans (le_max_right _ _) hn
  have hdiv_ge1 : 1 ≤ n / c := Nat.div_pos hnc hc
  have hmul_le : n ≤ 2 * c * (n / c) := by
    have hmod : n % c < c := Nat.mod_lt n hc
    have heq : n = c * (n / c) + n % c := (Nat.div_add_mod n c).symm
    nlinarith
  have hexp1 : 1 / (2 * (c : ℝ)) * (n : ℝ) ≤ ((n / c : ℕ) : ℝ) := by
    have hpos : (0 : ℝ) < 2 * (c : ℝ) := by positivity
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hpos]
    have : (n : ℝ) ≤ (2 * c * (n / c) : ℕ) := by exact_mod_cast hmul_le
    push_cast at this
    linarith
  have hpow1 : (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (n : ℝ)) ≤ ((2 ^ (n / c) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (n : ℝ))
        ≤ (2 : ℝ) ^ ((n / c : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp1
      _ = (2 : ℝ) ^ (n / c) := Real.rpow_natCast 2 (n / c)
      _ = ((2 ^ (n / c) : ℕ) : ℝ) := by push_cast; rfl
  have hpow2 : (2 : ℝ) ^ ((2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (n : ℝ))) ≤ ((2 ^ 2 ^ (n / c) : ℕ) : ℝ) := by
    calc (2 : ℝ) ^ ((2 : ℝ) ^ (1 / (2 * (c : ℝ)) * (n : ℝ)))
        ≤ (2 : ℝ) ^ ((2 ^ (n / c) : ℕ) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hpow1
      _ = (2 : ℝ) ^ (2 ^ (n / c)) := Real.rpow_natCast 2 (2 ^ (n / c))
      _ = ((2 ^ 2 ^ (n / c) : ℕ) : ℝ) := by push_cast; rfl
  have hram : ((2 ^ 2 ^ (n / c) : ℕ) : ℝ) ≤ (hypergraphRamsey 3 n : ℝ) := by
    exact_mod_cast hN n hnN
  exact hpow2.trans hram
