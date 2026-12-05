import OMAReductions.R_Erdos935_erdos_935_parts_i_R1

-- Credit: @Oceanswave
/-! Primorial powerful-part splitting (`Erdos935.erdos_935.parts.i.R1.H1`). -/

open Filter
open scoped Classical

private lemma B_two_ne_zero (m : ℕ) : Erdos367.B 2 m ≠ 0 := by
  unfold Erdos367.B
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  have hp_mem : p ∈ m.factorization.support := (Finset.mem_filter.mp hp).1
  have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp_mem)
  exact pow_ne_zero _ hp_prime.ne_zero

private lemma B_two_factorization (m p : ℕ) :
    (Erdos367.B 2 m).factorization p =
      if 2 ≤ m.factorization p then m.factorization p else 0 := by
  unfold Erdos367.B
  rw [Nat.factorization_prod]
  · simp only [Finsupp.finset_sum_apply]
    have hterm : ∀ q ∈ m.factorization.support.filter (fun i => 2 ≤ m.factorization i),
        (q ^ m.factorization q).factorization p =
          if q = p then m.factorization p else 0 := by
      intro q hq
      have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
      have hq_prime : Nat.Prime q :=
        Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
      rw [hq_prime.factorization_pow, Finsupp.single_apply]
      split_ifs with hqp
      · subst hqp; rfl
      · rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    split_ifs with hmem h2 h2
    · rfl
    · exact False.elim (h2 (Finset.mem_filter.mp hmem).2)
    · exfalso; apply hmem
      refine Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr (by omega), h2⟩
    · rfl
  · intro q hq
    have hq_supp : q ∈ m.factorization.support := (Finset.mem_filter.mp hq).1
    have hq_prime : Nat.Prime q :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hq_supp)
    exact pow_ne_zero _ hq_prime.ne_zero

theorem OMA.solution : OMA.R_Erdos935_erdos_935_parts_i_R1.H1 := by
  intro h2 ε hε ℓ hℓ
  let P : ℕ := ∏ p ∈ (Finset.Icc 1 ℓ).filter Nat.Prime, p
  have hP_pos : 0 < P := by
    refine Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  let C : ℕ := P ^ (ℓ + 1)
  have hC_pos : 0 < C := pow_pos hP_pos _
  have hP_fac : ∀ p : ℕ, Nat.Prime p → p ≤ ℓ → P.factorization p = 1 := by
    intro p hp hpℓ
    dsimp only [P]
    rw [Nat.factorization_prod]
    · simp only [Finsupp.finset_sum_apply]
      have hterm : ∀ q ∈ (Finset.Icc 1 ℓ).filter Nat.Prime,
          q.factorization p = if q = p then 1 else 0 := by
        intro q hq
        rw [(Finset.mem_filter.mp hq).2.factorization, Finsupp.single_apply]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [if_pos (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_le, hpℓ⟩, hp⟩)]
    · intro q hq; exact (Finset.mem_filter.mp hq).2.ne_zero
  have hdvd : ∀ n : ℕ, 1 ≤ n →
      Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ∣
        C * ∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m := by
    intro n hn
    have hprod_ne : (∏ m ∈ Finset.Icc n (n + ℓ), m) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega
    have hrhs_ne : C * ∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m ≠ 0 :=
      mul_ne_zero hC_pos.ne' (Finset.prod_ne_zero_iff.mpr fun m _ => B_two_ne_zero m)
    rw [← Nat.factorization_le_iff_dvd (B_two_ne_zero _) hrhs_ne]
    intro p
    rw [B_two_factorization, Nat.factorization_mul hC_pos.ne'
      (Finset.prod_ne_zero_iff.mpr fun m _ => B_two_ne_zero m),
      Nat.factorization_prod (fun m _ => B_two_ne_zero m),
      Nat.factorization_prod (fun m hm => by have := (Finset.mem_Icc.mp hm).1; omega)]
    simp only [Finsupp.add_apply, Finsupp.finset_sum_apply, B_two_factorization]
    by_cases hp : Nat.Prime p
    · by_cases hpℓ : p ≤ ℓ
      · have hCfac : C.factorization p = ℓ + 1 := by
          dsimp only [C]
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, hP_fac p hp hpℓ, mul_one]
        rw [hCfac]
        have hstep : ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p ≤
            ∑ m ∈ Finset.Icc n (n + ℓ), (1 + if 2 ≤ m.factorization p then m.factorization p else 0) := by
          refine Finset.sum_le_sum fun m _ => ?_
          split_ifs with h <;> omega
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul, mul_one] at hstep
        have hcard : n + ℓ + 1 - n = ℓ + 1 := by omega
        rw [hcard] at hstep
        split_ifs <;> omega
      · push Not at hpℓ
        have hatmost1 : ∀ m1 ∈ Finset.Icc n (n + ℓ), ∀ m2 ∈ Finset.Icc n (n + ℓ),
            m1.factorization p ≠ 0 → m2.factorization p ≠ 0 → m1 = m2 := by
          intro m1 hm1 m2 hm2 h1 h2
          have hd1 : p ∣ m1 := Nat.dvd_of_factorization_pos h1
          have hd2 : p ∣ m2 := Nat.dvd_of_factorization_pos h2
          have h1I := Finset.mem_Icc.mp hm1
          have h2I := Finset.mem_Icc.mp hm2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsub : p ∣ m2 - m1 := Nat.dvd_sub hd2 hd1
            have hle := Nat.le_of_dvd (by omega) hsub
            omega
          · have hsub : p ∣ m1 - m2 := Nat.dvd_sub hd1 hd2
            have hle := Nat.le_of_dvd (by omega) hsub
            omega
        by_cases hex : ∃ m0 ∈ Finset.Icc n (n + ℓ), m0.factorization p ≠ 0
        · obtain ⟨m0, hm0, hnz⟩ := hex
          have hsum1 : ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p = m0.factorization p := by
            rw [Finset.sum_eq_single m0]
            · intro m hm hne
              by_contra hm_nz
              exact hne (hatmost1 m hm m0 hm0 hm_nz hnz)
            · intro hnot; exact False.elim (hnot hm0)
          have hsum2 : ∑ m ∈ Finset.Icc n (n + ℓ),
              (if 2 ≤ m.factorization p then m.factorization p else 0) =
              if 2 ≤ m0.factorization p then m0.factorization p else 0 := by
            rw [Finset.sum_eq_single m0]
            · intro m hm hne
              have hm0' : m.factorization p = 0 := by
                by_contra hm_nz; exact hne (hatmost1 m hm m0 hm0 hm_nz hnz)
              simp [hm0']
            · intro hnot; exact False.elim (hnot hm0)
          rw [hsum1, hsum2]
          omega
        · push Not at hex
          have hsum0 : ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p = 0 :=
            Finset.sum_eq_zero fun m hm => hex m hm
          rw [hsum0]
          simp
    · have hsum0 : ∑ m ∈ Finset.Icc n (n + ℓ), m.factorization p = 0 :=
        Finset.sum_eq_zero fun m _ => Nat.factorization_eq_zero_of_not_prime m hp
      rw [hsum0]
      simp
  have hsmall : ∀ᶠ n : ℕ in atTop,
      ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε / 2) :=
    h2 (ε / 2) (by linarith) ℓ hℓ
  have hpow_gt : ∀ᶠ n : ℕ in atTop, (C : ℝ) ≤ (n : ℝ) ^ (ε / 2) := by
    have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < ε / 2)).comp tendsto_natCast_atTop_atTop
    exact (tendsto_atTop.mp ht) (C : ℝ)
  filter_upwards [hsmall, hpow_gt, eventually_ge_atTop 1] with n hn_small hn_pow hn1
  have hle_nat : Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) ≤
      C * ∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m :=
    Nat.le_of_dvd (Nat.mul_pos hC_pos (Finset.prod_pos fun m _ => Nat.pos_of_ne_zero (B_two_ne_zero m)))
      (hdvd n hn1)
  have hle_real : ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) ≤
      (C : ℝ) * ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) := by
    exact_mod_cast hle_nat
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hC_posR : (0 : ℝ) < (C : ℝ) := by exact_mod_cast hC_pos
  have hprod_nonneg : (0 : ℝ) ≤ ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) :=
    Nat.cast_nonneg _
  calc ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ)
      ≤ (C : ℝ) * ((∏ m ∈ Finset.Icc n (n + ℓ), Erdos367.B 2 m : ℕ) : ℝ) := hle_real
    _ < (C : ℝ) * (n : ℝ) ^ (2 + ε / 2) := mul_lt_mul_of_pos_left hn_small hC_posR
    _ ≤ (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (2 + ε / 2) :=
        mul_le_mul_of_nonneg_right hn_pow (by positivity)
    _ = (n : ℝ) ^ (2 + ε) := by
        rw [← Real.rpow_add hn_pos]
        congr 1; ring
