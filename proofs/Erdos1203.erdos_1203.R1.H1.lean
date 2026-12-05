import OMAReductions.R_Erdos1203_erdos_1203_R1

/-! Proof of H1 for Erdos1203.erdos_1203.R1. -/

open Filter ArithmeticFunction
open scoped omega

private lemma prod_primeFactors_le {m : ℕ} (hm : 1 ≤ m) :
    ∏ p ∈ m.primeFactors, p ≤ m :=
  Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd m)

private lemma half_pow_le_prod_primeFactors {m : ℕ} (hm : 1 ≤ m) :
    (m.primeFactors.card / 2) ^ (m.primeFactors.card / 2) ≤ m := by
  let S := m.primeFactors
  let r := S.card
  let h := r / 2
  by_cases hh : h = 0
  · change h ^ h ≤ m; rw [hh, pow_zero]; exact hm
  let big := S.filter (fun p => h ≤ p)
  have hsmall_le : (S.filter (fun p => p < h)).card ≤ h := by
    have hsub : S.filter (fun p => p < h) ⊆ Finset.range h := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    exact le_trans (Finset.card_le_card hsub) (by simp)
  have hpart : (S.filter (fun p => p < h)).card + big.card = r := by
    have hdisj : Disjoint (S.filter (fun p => p < h)) big :=
      Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    have hunion : S.filter (fun p => p < h) ∪ big = S := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, big]
      constructor
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
      · intro hp; by_cases hph : p < h
        · exact Or.inl ⟨hp, hph⟩
        · exact Or.inr ⟨hp, by omega⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbig_ge : h ≤ big.card := by omega
  have hpow_le_big : h ^ big.card ≤ ∏ p ∈ big, p := by
    calc h ^ big.card = ∏ _p ∈ big, h := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ big, p := Finset.prod_le_prod' (fun p hp => (Finset.mem_filter.mp hp).2)
  have hpow_mono : h ^ h ≤ h ^ big.card := Nat.pow_le_pow_right (by omega) hbig_ge
  have hbig_le_S : ∏ p ∈ big, p ≤ ∏ p ∈ S, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_le
  exact le_trans hpow_mono (le_trans hpow_le_big (le_trans hbig_le_S (prod_primeFactors_le hm)))

private lemma omega_eq_primeFactors_card (m : ℕ) : (ω m : ℕ) = m.primeFactors.card := by
  rw [ArithmeticFunction.cardDistinctFactors_apply, ← List.card_toFinset]
  rfl

private lemma bddAbove_F_terms (n : ℕ) :
    BddAbove (Set.range (fun k : ℕ => (ω (n + k) : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))) := by
  let K : ℕ := max n 16
  let M₀ : ℝ := (Finset.range K).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩
    (fun k => (ω (n + k) : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)))
  refine ⟨max M₀ 32, ?_⟩
  rintro _ ⟨k, rfl⟩
  by_cases hk : k < K
  · exact le_trans (Finset.le_sup' (f := fun j => (ω (n + j) : ℝ) * (Real.log (Real.log (j : ℝ)) / Real.log (j : ℝ)))
      (Finset.mem_range.mpr hk)) (le_max_left _ _)
  · refine le_trans ?_ (le_max_right M₀ 32)
    have hkK : K ≤ k := by omega
    have hkn : n ≤ k := le_trans (le_max_left n 16) hkK
    have hk16 : 16 ≤ k := le_trans (le_max_right n 16) hkK
    have hlogk_gt : 2 < Real.log (k : ℝ) := by
      have h16 : (2 : ℝ) ^ 4 ≤ (k : ℝ) := by exact_mod_cast (show 16 ≤ k by omega)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ 4) h16
      rw [Real.log_pow] at h1
      norm_num at h1
      linarith
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
    have hloglog_pos : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos (by linarith)
    dsimp only
    rw [omega_eq_primeFactors_card]
    set r := (n + k).primeFactors.card
    by_cases hr : (r : ℝ) ≤ 4 * Real.sqrt (Real.log (k : ℝ))
    · have hll_le : Real.log (Real.log (k : ℝ)) ≤ 2 * Real.sqrt (Real.log (k : ℝ)) := by
        have hsqrt_pos : 0 < Real.sqrt (Real.log (k : ℝ)) := Real.sqrt_pos.mpr hlogk_pos
        have hlog_sq : Real.log (Real.log (k : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (k : ℝ))) := by
          conv_lhs => rw [← Real.sq_sqrt hlogk_pos.le]
          rw [Real.log_pow]
          norm_num
        have hle1 : Real.log (Real.sqrt (Real.log (k : ℝ))) ≤ Real.sqrt (Real.log (k : ℝ)) :=
          le_trans (Real.log_le_sub_one_of_pos hsqrt_pos) (by linarith)
        linarith
      have hprod : (r : ℝ) * Real.log (Real.log (k : ℝ)) ≤ 8 * Real.log (k : ℝ) := by
        calc (r : ℝ) * Real.log (Real.log (k : ℝ))
            ≤ (4 * Real.sqrt (Real.log (k : ℝ))) * (2 * Real.sqrt (Real.log (k : ℝ))) :=
              mul_le_mul hr hll_le hloglog_pos.le (by positivity)
          _ = 8 * (Real.sqrt (Real.log (k : ℝ)) * Real.sqrt (Real.log (k : ℝ))) := by ring
          _ = 8 * Real.log (k : ℝ) := by rw [Real.mul_self_sqrt hlogk_pos.le]
      rw [mul_div_assoc', div_le_iff₀ hlogk_pos]
      linarith
    · push Not at hr
      have hr_big : 4 ≤ r := by
        have hsq1 : (1 : ℝ) < Real.sqrt (Real.log (k : ℝ)) := by
          rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
        have : (4 : ℝ) < (r : ℝ) := by linarith
        have : 4 < r := by exact_mod_cast this
        omega
      let h := r / 2
      have hh_ge : (r : ℝ) / 4 ≤ (h : ℝ) := by
        have : r ≤ 4 * h := by omega
        have : (r : ℝ) ≤ 4 * (h : ℝ) := by exact_mod_cast this
        linarith
      have hh_gt_sqrt : Real.sqrt (Real.log (k : ℝ)) < (h : ℝ) := by linarith
      have hlogh : (1 / 2 : ℝ) * Real.log (Real.log (k : ℝ)) < Real.log (h : ℝ) := by
        have h1 : Real.log (Real.sqrt (Real.log (k : ℝ))) < Real.log (h : ℝ) :=
          Real.log_lt_log (Real.sqrt_pos.mpr hlogk_pos) hh_gt_sqrt
        have h2 : Real.log (Real.log (k : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (k : ℝ))) := by
          conv_lhs => rw [← Real.sq_sqrt hlogk_pos.le]
          rw [Real.log_pow]
          norm_num
        linarith
      have hpow_nat : h ^ h ≤ n + k := half_pow_le_prod_primeFactors (by omega)
      have hnk_le_k2 : n + k ≤ k ^ 2 := by nlinarith
      have hpow_r : ((h : ℝ)) ^ h ≤ (k : ℝ) ^ 2 := by
        exact_mod_cast le_trans hpow_nat hnk_le_k2
      have hlog_pow : (h : ℝ) * Real.log (h : ℝ) ≤ 2 * Real.log (k : ℝ) := by
        have hh_pos : (0 : ℝ) < (h : ℝ) := lt_trans (Real.sqrt_pos.mpr hlogk_pos) hh_gt_sqrt
        have h1 := Real.log_le_log (pow_pos hh_pos h) hpow_r
        rw [Real.log_pow, Real.log_pow] at h1
        norm_num at h1
        exact h1
      have hmul_le : ((r : ℝ) / 4) * ((1 / 2 : ℝ) * Real.log (Real.log (k : ℝ))) ≤ (h : ℝ) * Real.log (h : ℝ) :=
        mul_le_mul hh_ge hlogh.le (by positivity) (Nat.cast_nonneg h)
      rw [mul_div_assoc', div_le_iff₀ hlogk_pos]
      linarith

private lemma log_ratio_lower_bound {k : ℕ} (hk : 3 ≤ k) :
    ((Nat.log 2 (Nat.log 2 k) + 1 : ℕ) : ℝ) / (72 * (Nat.log 2 k : ℝ)) ≤
      Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlog2_lt : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  let L := Nat.log 2 k
  have hL1 : 1 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (by omega : 0 < L)
  have hpow_lo : (2 : ℝ) ^ L ≤ (k : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hpow_hi : (k : ℝ) < (2 : ℝ) ^ (L + 1) := by exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < 2) k
  have hlogk_lo : (L : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ L) hpow_lo
    rwa [Real.log_pow] at h1
  have hlogk_hi : Real.log (k : ℝ) < ((L : ℝ) + 1) * Real.log 2 := by
    have h1 := Real.log_lt_log (by exact_mod_cast (by omega : 0 < k)) hpow_hi
    rw [Real.log_pow] at h1
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hlogk_le_2L : Real.log (k : ℝ) ≤ 2 * (L : ℝ) * Real.log 2 := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
    nlinarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  by_cases hk16 : k < 16
  · have hL_le3 : L ≤ 3 := by
      have : k < 2 ^ 4 := by omega
      have := Nat.log_lt_of_lt_pow (by omega : k ≠ 0) this
      omega
    have hLL_le1 : Nat.log 2 L ≤ 1 := by
      have : L < 2 ^ 2 := by omega
      have := Nat.log_lt_of_lt_pow (by omega : L ≠ 0) this
      omega
    have h3_le : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog3_gt : (109 / 100 : ℝ) < Real.log (3 : ℝ) := by
      have he1 : Real.exp 1 < 2.72 := by have := Real.exp_one_lt_d9; linarith
      have he2 : Real.exp (9 / 100 : ℝ) ≤ 100 / 91 := by
        have h := Real.add_one_le_exp (-(9 / 100 : ℝ))
        have hmul : Real.exp (9 / 100 : ℝ) * Real.exp (-(9 / 100 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        have hpos : 0 < Real.exp (9 / 100 : ℝ) := Real.exp_pos _
        nlinarith
      have hexp : Real.exp (109 / 100 : ℝ) < 3 := by
        have hsplit : (109 / 100 : ℝ) = 1 + 9 / 100 := by norm_num
        rw [hsplit, Real.exp_add]
        nlinarith [Real.exp_pos (9 / 100 : ℝ)]
      have hlog := Real.log_lt_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at hlog
    have hlog_log3 : (1 / 20 : ℝ) ≤ Real.log (Real.log (k : ℝ)) := by
      have hlogk_ge : (109 / 100 : ℝ) < Real.log (k : ℝ) := lt_of_lt_of_le hlog3_gt (Real.log_le_log (by norm_num) h3_le)
      have hexp : Real.exp (1 / 20 : ℝ) ≤ 109 / 100 := by
        have h := Real.add_one_le_exp (-(1 / 20 : ℝ))
        have hmul : Real.exp (1 / 20 : ℝ) * Real.exp (-(1 / 20 : ℝ)) = 1 := by
          rw [← Real.exp_add]; simp
        nlinarith [Real.exp_pos (1 / 20 : ℝ)]
      have h1 := Real.log_le_log (Real.exp_pos _) (le_trans hexp hlogk_ge.le)
      rwa [Real.log_exp] at h1
    have hnum_le : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show Nat.log 2 L + 1 ≤ 2 by omega)
    have hlog2_lt7 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
    rw [div_le_div_iff₀ (by positivity) hlogk_pos]
    nlinarith
  · have hk16' : 16 ≤ k := by omega
    have hL4 : 4 ≤ L := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    let LL := Nat.log 2 L
    have hLL2 : 2 ≤ LL := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    have hpowL : (2 : ℝ) ^ LL ≤ (L : ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have hlogk_ge_2 : (2 : ℝ) ^ (LL - 1) ≤ Real.log (k : ℝ) := by
      have h2pow : (2 : ℝ) ^ LL = (2 : ℝ) ^ (LL - 1) * 2 := by
        have : LL = (LL - 1) + 1 := by omega
        conv_lhs => rw [this, pow_succ]
      nlinarith
    have hll_ge : ((LL - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.log (k : ℝ)) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ (LL - 1)) hlogk_ge_2
      rwa [Real.log_pow] at h1
    have hLL_sub : ((LL + 1 : ℕ) : ℝ) ≤ 3 * ((LL - 1 : ℕ) : ℝ) := by
      have : LL + 1 ≤ 3 * (LL - 1) := by omega
      exact_mod_cast this
    rw [div_le_div_iff₀ (by positivity) hlogk_pos]
    have h1 : ((LL + 1 : ℕ) : ℝ) * Real.log (k : ℝ) ≤ 6 * ((LL - 1 : ℕ) : ℝ) * (L : ℝ) * Real.log 2 := by
      have := mul_le_mul hLL_sub hlogk_le_2L hlogk_pos.le (by positivity)
      linarith
    have h2 : 6 * ((LL - 1 : ℕ) : ℝ) * (L : ℝ) * Real.log 2 ≤ 72 * (L : ℝ) * Real.log (Real.log (k : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hll_ge (by positivity : (0 : ℝ) ≤ 6 * (L : ℝ))
      have hll_nn : 0 ≤ Real.log (Real.log (k : ℝ)) := by
        have : (0 : ℝ) ≤ ((LL - 1 : ℕ) : ℝ) * Real.log 2 := by positivity
        linarith
      nlinarith
    linarith

theorem OMA.solution : OMA.R_Erdos1203_erdos_1203_R1.H1 := by
  intro h2
  rw [Filter.tendsto_atTop_atTop]
  intro B
  obtain ⟨M, hM⟩ := exists_nat_ge (max (72 * B) 0)
  obtain ⟨N₀, hN₀⟩ := h2 M
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨k, hk3, hMk⟩ := hN₀ n hn
  have hL_pos : (0 : ℝ) < (Nat.log 2 k : ℝ) := by
    have : 1 ≤ Nat.log 2 k := (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr (by omega)
    exact_mod_cast (by omega : 0 < Nat.log 2 k)
  have hMk_r : (M : ℝ) * (Nat.log 2 k : ℝ) ≤
      ((n + k).primeFactors.card : ℝ) * ((Nat.log 2 (Nat.log 2 k) + 1 : ℕ) : ℝ) := by
    exact_mod_cast hMk
  have hM72 : (M : ℝ) / 72 ≤ ((n + k).primeFactors.card : ℝ) *
      (((Nat.log 2 (Nat.log 2 k) + 1 : ℕ) : ℝ) / (72 * (Nat.log 2 k : ℝ))) := by
    rw [mul_div_assoc', div_le_div_iff₀ (by norm_num : (0 : ℝ) < 72) (by positivity)]
    linarith
  have hterm_ge : (M : ℝ) / 72 ≤
      (ω (n + k) : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) := by
    rw [omega_eq_primeFactors_card]
    exact le_trans hM72 (mul_le_mul_of_nonneg_left (log_ratio_lower_bound hk3) (Nat.cast_nonneg _))
  have hciSup : (ω (n + k) : ℝ) * (Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ)) ≤ Erdos1203.F n :=
    le_ciSup (bddAbove_F_terms n) k
  have hB_le : B ≤ (M : ℝ) / 72 := by
    have : 72 * B ≤ (M : ℝ) := le_trans (le_max_left _ _) hM
    linarith
  exact le_trans hB_le (le_trans hterm_ge hciSup)
