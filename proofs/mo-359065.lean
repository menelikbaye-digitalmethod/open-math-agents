import OMAStatements.S_mo_359065

open Filter
open scoped Topology BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_359065.main) := by
  intro hmain
  let Q : ℕ → Polynomial ℝ := fun n =>
    ∑ k ∈ Finset.range (n + 1),
      (Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * (1 - Polynomial.X)) *
        Polynomial.C ((n.choose k : ℝ) * (n.descFactorial k : ℝ) * (n : ℝ) ^ (n - k)) *
        (1 - Polynomial.X) ^ k * Polynomial.X ^ (2 * (n - k))
  have hQ_ne : ∀ n : ℕ, 1 ≤ n → Q n ≠ 0 := by
    intro n hn h0
    have hc1 : (Q n).coeff 1 = 0 := by rw [h0, Polynomial.coeff_zero]
    dsimp only [Q] at hc1
    rw [Finset.sum_range_succ, Polynomial.coeff_add, Polynomial.finsetSum_coeff] at hc1
    have hlt_zero : ∑ k ∈ Finset.range n,
        ((Polynomial.C (k : ℝ) - Polynomial.C (n : ℝ) * (1 - Polynomial.X)) *
          Polynomial.C ((n.choose k : ℝ) * (n.descFactorial k : ℝ) * (n : ℝ) ^ (n - k)) *
          (1 - Polynomial.X) ^ k * Polynomial.X ^ (2 * (n - k))).coeff 1 = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [Polynomial.coeff_mul_X_pow']
      rw [if_neg (by omega)]
    rw [hlt_zero, zero_add] at hc1
    have hlast :
        ((Polynomial.C (n : ℝ) - Polynomial.C (n : ℝ) * (1 - Polynomial.X)) *
          Polynomial.C ((n.choose n : ℝ) * (n.descFactorial n : ℝ) * (n : ℝ) ^ (n - n)) *
          (1 - Polynomial.X) ^ n * Polynomial.X ^ (2 * (n - n))).coeff 1 =
        (n : ℝ) * (n.factorial : ℝ) := by
      have hrew :
          (Polynomial.C (n : ℝ) - Polynomial.C (n : ℝ) * (1 - Polynomial.X)) *
            Polynomial.C ((n.choose n : ℝ) * (n.descFactorial n : ℝ) * (n : ℝ) ^ (n - n)) *
            (1 - Polynomial.X) ^ n * Polynomial.X ^ (2 * (n - n)) =
          (Polynomial.C ((n : ℝ) * (n.factorial : ℝ)) * (1 - Polynomial.X) ^ n) * Polynomial.X := by
        simp only [Nat.choose_self, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_zero,
          Nat.cast_one, one_mul, mul_one, map_mul]
        ring
      rw [hrew, Polynomial.coeff_mul_X, Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero]
      simp
    rw [hlast] at hc1
    have hpos : 0 < (n : ℝ) * (n.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (Nat.factorial_pos n))
    linarith
  let bad : Set ℝ := ⋃ (n : ℕ) (_ : 1 ≤ n), {q : ℝ | (Q n).IsRoot q}
  have hbad_count : bad.Countable := by
    refine Set.countable_iUnion fun n => Set.countable_iUnion fun hn => ?_
    exact (Polynomial.finite_setOfPred_isRoot (hQ_ne n hn)).countable
  have hIoo_uncount : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    intro hc
    have hle := Cardinal.mk_le_aleph0_iff.mpr hc.to_subtype
    rw [Cardinal.mk_Ioo_real (by norm_num : (0 : ℝ) < 1)] at hle
    exact not_le.mpr Cardinal.aleph0_lt_continuum hle
  have hex_q : ∃ q ∈ Set.Ioo (0 : ℝ) 1, q ∉ bad := by
    by_contra hall
    push Not at hall
    exact hIoo_uncount (hbad_count.mono hall)
  obtain ⟨q, ⟨hq0, hq1⟩, hq_nbad⟩ := hex_q
  have hq_ne : q ≠ 0 := ne_of_gt hq0
  have hε_lim : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0) := tendsto_const_nhds
  have hm_lim : Tendsto (fun n : ℕ => (n : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop 1] with n hn
    have hn1 : 1 ≤ n := hn
    have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (div_self hne).symm
  obtain ⟨C, _, hC⟩ := hmain q hq0 hq1 (fun _ => 0) (fun n => n)
    (fun _ => by linarith) hε_lim hm_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hC
  let n : ℕ := max N 1
  have hn1 : 1 ≤ n := le_max_right N 1
  have hnN : N ≤ n := le_max_left N 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  have hbound := hN n hnN
  rw [div_self hn_ne, sub_self, abs_zero, add_zero, mul_zero] at hbound
  have hmean_eq : OMA.S_mo_359065.mean n n q 0 / (n : ℝ) = 1 - q :=
    sub_eq_zero.mp (abs_nonpos_iff.mp hbound)
  have hden_pos : 0 < ∑ k ∈ Finset.range (n + 1), OMA.S_mo_359065.weight n n k q 0 := by
    have hterm_nn : ∀ k ∈ Finset.range (n + 1), 0 ≤ OMA.S_mo_359065.weight n n k q 0 := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold OMA.S_mo_359065.weight
      rw [if_pos hkn]
      have h1q : 0 ≤ (1 - q) / q := div_nonneg (by linarith) (le_of_lt hq0)
      positivity
    have hterm0 : 0 < OMA.S_mo_359065.weight n n 0 q 0 := by
      unfold OMA.S_mo_359065.weight
      rw [if_pos (Nat.zero_le n)]
      simp only [Nat.choose_zero_right, Nat.descFactorial_zero, Nat.cast_one, pow_zero, mul_one,
        one_mul, Nat.sub_zero, add_zero]
      positivity
    exact lt_of_lt_of_le hterm0
      (Finset.single_le_sum hterm_nn (Finset.mem_range.mpr (Nat.succ_pos n)))
  have hnum_eq : ∑ k ∈ Finset.range (n + 1), (k : ℝ) * OMA.S_mo_359065.weight n n k q 0 =
      (n : ℝ) * (1 - q) * ∑ k ∈ Finset.range (n + 1), OMA.S_mo_359065.weight n n k q 0 := by
    unfold OMA.S_mo_359065.mean at hmean_eq
    rw [div_div, div_eq_iff (mul_ne_zero (ne_of_gt hden_pos) hn_ne)] at hmean_eq
    linarith
  have hQ_eval : (Q n).eval q = 0 := by
    have hterm_eval : ∀ k ∈ Finset.range (n + 1),
        q ^ n * (((k : ℝ) - (n : ℝ) * (1 - q)) * OMA.S_mo_359065.weight n n k q 0) =
        ((k : ℝ) - (n : ℝ) * (1 - q)) *
          ((n.choose k : ℝ) * (n.descFactorial k : ℝ) * (n : ℝ) ^ (n - k)) *
          (1 - q) ^ k * q ^ (2 * (n - k)) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      unfold OMA.S_mo_359065.weight
      rw [if_pos hkn, add_zero, div_pow, mul_pow]
      have hq_pow : q ^ n * (q ^ k)⁻¹ * q ^ (n - k) = q ^ (2 * (n - k)) := by
        have h1 : q ^ n = q ^ (n - k) * q ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkn]
        rw [h1, mul_inv_cancel_right₀ (pow_ne_zero k hq_ne), ← pow_add, two_mul]
      calc q ^ n * (((k : ℝ) - (n : ℝ) * (1 - q)) *
            ((n.choose k : ℝ) * (n.descFactorial k : ℝ) * ((1 - q) ^ k / q ^ k) *
              ((n : ℝ) ^ (n - k) * q ^ (n - k))))
          = ((k : ℝ) - (n : ℝ) * (1 - q)) *
              ((n.choose k : ℝ) * (n.descFactorial k : ℝ) * (n : ℝ) ^ (n - k)) *
              (1 - q) ^ k * (q ^ n * (q ^ k)⁻¹ * q ^ (n - k)) := by
            rw [div_eq_mul_inv]; ring
        _ = _ := by rw [hq_pow]
    have hsum_zero : ∑ k ∈ Finset.range (n + 1),
        q ^ n * (((k : ℝ) - (n : ℝ) * (1 - q)) * OMA.S_mo_359065.weight n n k q 0) = 0 := by
      rw [← Finset.mul_sum]
      have hsub : ∑ k ∈ Finset.range (n + 1),
          ((k : ℝ) - (n : ℝ) * (1 - q)) * OMA.S_mo_359065.weight n n k q 0 = 0 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
        linarith
      rw [hsub, mul_zero]
    rw [← hsum_zero]
    dsimp only [Q]
    rw [Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hterm_eval k hk]
    simp [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_one]
  exact hq_nbad (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hn1, hQ_eval⟩⟩)
