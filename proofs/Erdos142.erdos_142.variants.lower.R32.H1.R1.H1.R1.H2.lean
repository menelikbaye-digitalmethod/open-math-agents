import OMAReductions.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R32.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R32.H1.R1.H1.R1
-- Credit: @josusanmartin
-- Take j = 3 log2 m + 3: then m ^ 3 is below 2 ^ j, and a polynomial in log2 m is eventually below m.

lemma oma_poly_two_pow (C : ℕ) : ∃ K, ∀ k ≥ K, (4 * k) ^ C ≤ 2 ^ k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have hpos : (0 : ℝ) < 1 / 4 ^ C := by positivity
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds hpos))
  refine ⟨K, fun k hk => ?_⟩
  have h1 := hK k hk
  have h2 : ((4 * k : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ k := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)] at h1
    push_cast
    rw [mul_pow]
    nlinarith
  exact_mod_cast h2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R32_H1_R1_H1_R1.H2 := by
  intro C J
  obtain ⟨K, hK⟩ := oma_poly_two_pow C
  refine Filter.eventually_atTop.mpr ⟨2 ^ (K + J + 3), fun m hm => ?_⟩
  have hm0 : m ≠ 0 := by have : 0 < 2 ^ (K + J + 3) := by positivity
                         omega
  have hk : K + J + 3 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by norm_num) hm
  have hlt : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hle : 2 ^ Nat.log 2 m ≤ m := Nat.pow_log_le_self 2 hm0
  refine ⟨3 * Nat.log 2 m + 3, by omega, ?_, ?_⟩
  · have e : 2 ^ (3 * Nat.log 2 m + 3) = (2 ^ (Nat.log 2 m + 1)) ^ 3 := by
      rw [← pow_mul]; ring_nf
    rw [e]
    exact Nat.pow_le_pow_left hlt.le 3
  · calc (3 * Nat.log 2 m + 3) ^ C ≤ (4 * Nat.log 2 m) ^ C := Nat.pow_le_pow_left (by omega) C
      _ ≤ 2 ^ Nat.log 2 m := hK _ (by omega)
      _ ≤ m := hle
