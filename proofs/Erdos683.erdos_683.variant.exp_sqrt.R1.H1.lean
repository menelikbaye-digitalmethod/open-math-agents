import OMAReductions.R_Erdos683_erdos_683_variant_exp_sqrt_R1

/-!
# Proof of `OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1.H1`

Discharges all `k < max K₀ (16 * C ^ 2)` unconditionally using `2 ≤ Erdos683.P n k`
and `Real.exp (c * √k) < 2` for `c = Real.log 2 / (4 * max C (K₀ + 1))`, and
transfers the prime divisor `p ∣ n.choose k` to `Erdos683.P n k` via `Finset.le_sup`.
-/

private lemma two_le_P {n k : ℕ} (hk : 0 < k) (hkn : 2 * k ≤ n) : 2 ≤ Erdos683.P n k := by
  have hgt1 : 1 < n.choose k := by
    have hpos : 0 < (n - 1).choose (k - 1) := Nat.choose_pos (by omega)
    have hmul : n.choose k * k = n * (n - 1).choose (k - 1) := by
      have h := Nat.add_one_mul_choose_eq (n - 1) (k - 1)
      have hn1 : n - 1 + 1 = n := by omega
      have hk1 : k - 1 + 1 = k := by omega
      rw [hn1, hk1] at h
      simpa [mul_comm] using h.symm
    have hge : n ≤ n.choose k * k := by
      calc
        n = n * 1 := (mul_one n).symm
        _ ≤ n * (n - 1).choose (k - 1) := Nat.mul_le_mul_left n hpos
        _ = n.choose k * k := hmul.symm
    by_contra hle
    have hle1 : n.choose k ≤ 1 := by omega
    have : n.choose k * k ≤ 1 * k := Nat.mul_le_mul_right k hle1
    omega
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hgt1.ne'
  have hmem : p ∈ (n.choose k).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, hpdvd, by omega⟩
  exact le_trans hp.two_le (Finset.le_sup (f := id) hmem)

theorem OMA.solution : OMA.R_Erdos683_erdos_683_variant_exp_sqrt_R1.H1 := by
  rintro ⟨C, K₀, hC1, hbound⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set M : ℕ := max (4 * C) (K₀ + 1)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  refine ⟨Real.log 2 / (M : ℝ), by positivity, fun n k ⟨hk0, hkn2⟩ => ?_⟩
  have h2kn : 2 * k ≤ n := by omega
  by_cases hk_small : k < max K₀ (16 * C * C)
  · have hP2 : (2 : ℝ) ≤ (Erdos683.P n k : ℝ) := by exact_mod_cast two_le_P hk0 h2kn
    have hsqrt_lt : Real.sqrt (k : ℝ) < (M : ℝ) := by
      rw [Real.sqrt_lt' hM_pos]
      have hsq : k < M * M := by
        have hM4C : 4 * C ≤ M := le_max_left _ _
        have hMK0 : K₀ + 1 ≤ M := le_max_right _ _
        rcases lt_max_iff.mp hk_small with h1 | h2
        · have : K₀ + 1 ≤ M * M := le_trans hMK0 (Nat.le_mul_self M)
          omega
        · have : 16 * C * C = (4 * C) * (4 * C) := by ring
          have : (4 * C) * (4 * C) ≤ M * M := Nat.mul_le_mul hM4C hM4C
          omega
      have : (k : ℝ) < ((M * M : ℕ) : ℝ) := by exact_mod_cast hsq
      push_cast at this
      linarith
    have hexp_lt2 : Real.exp (Real.log 2 / (M : ℝ) * Real.sqrt (k : ℝ)) < 2 := by
      have hlt : Real.log 2 / (M : ℝ) * Real.sqrt (k : ℝ) < Real.log 2 := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
        exact mul_lt_mul_of_pos_left hsqrt_lt hlog2_pos
      calc
        Real.exp (Real.log 2 / (M : ℝ) * Real.sqrt (k : ℝ))
            < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hlt
        _ = 2 := Real.exp_log (by norm_num)
    exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hexp_lt2 hP2)
  · have hk_geK0 : K₀ ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_lt hk_small)
    have hk_ge16 : 16 * C * C ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_lt hk_small)
    obtain ⟨p, hp, hpdvd, hor⟩ := hbound n k hk_geK0 h2kn
    have hch_ne0 : n.choose k ≠ 0 := (Nat.choose_pos (by omega)).ne'
    have hp_le_P : p ≤ Erdos683.P n k :=
      Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, hpdvd, hch_ne0⟩)
    rcases hor with hgt_nk | hge_pow
    · have hlt_nk : ((n - k + 1 : ℕ) : ℝ) < (Erdos683.P n k : ℝ) := by
        exact_mod_cast lt_of_lt_of_le hgt_nk hp_le_P
      exact lt_of_le_of_lt (min_le_left _ _) hlt_nk
    · have hs_ge : 4 * C ≤ Nat.sqrt k := by
        rw [Nat.le_sqrt]
        linarith
      have hsqrt_lt : Real.sqrt (k : ℝ) < (Nat.sqrt k : ℝ) + 1 := by
        rw [Real.sqrt_lt' (by positivity)]
        have hlt_nat : k < (Nat.sqrt k + 1) * (Nat.sqrt k + 1) := Nat.lt_succ_sqrt k
        have : (k : ℝ) < (((Nat.sqrt k + 1) * (Nat.sqrt k + 1) : ℕ) : ℝ) := by
          exact_mod_cast hlt_nat
        push_cast at this
        linarith
      have hq_ge : (Nat.sqrt k : ℝ) + 1 < (M : ℝ) * ((Nat.sqrt k / C : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod (Nat.sqrt k) C
        have hmod : Nat.sqrt k % C < C := Nat.mod_lt _ hC1
        have hq4 : 4 ≤ Nat.sqrt k / C := (Nat.le_div_iff_mul_le hC1).mpr (by linarith)
        have hM4C : 4 * C ≤ M := le_max_left _ _
        have hnat_lt : Nat.sqrt k + 1 < M * (Nat.sqrt k / C) := by
          have h1 : Nat.sqrt k < C * (Nat.sqrt k / C) + C := by omega
          have h2 : 4 * C * (Nat.sqrt k / C) ≤ M * (Nat.sqrt k / C) :=
            Nat.mul_le_mul_right _ hM4C
          nlinarith
        exact_mod_cast hnat_lt
      have hexp_lt : Real.exp (Real.log 2 / (M : ℝ) * Real.sqrt (k : ℝ)) <
          ((2 ^ (Nat.sqrt k / C) : ℕ) : ℝ) := by
        have h2pow : ((2 ^ (Nat.sqrt k / C) : ℕ) : ℝ) =
            Real.exp (((Nat.sqrt k / C : ℕ) : ℝ) * Real.log 2) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
            Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
        rw [h2pow]
        apply Real.exp_lt_exp.mpr
        rw [div_mul_eq_mul_div, div_lt_iff₀ hM_pos]
        have hlt1 : Real.sqrt (k : ℝ) < (M : ℝ) * ((Nat.sqrt k / C : ℕ) : ℝ) :=
          lt_trans hsqrt_lt hq_ge
        have := mul_lt_mul_of_pos_left hlt1 hlog2_pos
        linarith
      have hpow_le_P : ((2 ^ (Nat.sqrt k / C) : ℕ) : ℝ) ≤ (Erdos683.P n k : ℝ) := by
        exact_mod_cast le_trans hge_pow hp_le_P
      exact lt_of_le_of_lt (min_le_right _ _) (lt_of_lt_of_le hexp_lt hpow_le_P)
