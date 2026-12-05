import OMAReductions.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2

-- Step Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R4.H2.R1.H2.R1.H2.R2
-- Credit: @josusanmartin
-- If p ^ (v + 1) q = t - i with i at most k and p ^ (2 k + 2) dividing t, then p ^ (v + 1) divides i, so q is congruent to minus a small number modulo a high power of p, which forces at least v + 1 carries in q + q and hence p-adic valuation of the central binomial coefficient at least v + 1 by Kummer.

lemma oma_lt2 (k : ℕ) : k < 2 ^ k ∧ 2 * k ≤ 2 ^ k + 2 := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R1_H2_R1_H2_R2.H1 := by
  intro k t ht m hm p q hp hpk heq
  have : Fact p.Prime := ⟨hp⟩
  rw [Set.mem_Ico] at hm
  obtain ⟨hm1, hm2⟩ := hm
  obtain ⟨i, hi⟩ : ∃ i, t = m + i := ⟨t - m, by omega⟩
  have hi1 : 1 ≤ i := by omega
  have hik : i ≤ k := by omega
  have hp2 := hp.two_le
  have hpt : p ^ (2 * k + 2) ∣ t :=
    (pow_dvd_pow_of_dvd (Nat.dvd_factorial hp.pos (by omega)) _).trans ht
  have hkpow : ∀ j, k + 1 ≤ j → 2 * k < p ^ j := by
    intro j hj
    have h1 : 2 ^ j ≤ p ^ j := Nat.pow_le_pow_left hp2 j
    have h2 : 2 ^ (k + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    have h3 := (oma_lt2 k).1
    have h4 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega
  obtain ⟨v, hv⟩ : ∃ v, v = q.centralBinom.factorization p := ⟨_, rfl⟩
  rw [← hv] at heq
  have hmq : p ^ (v + 1) ∣ m := Dvd.intro q heq
  have hsN : v + 1 ≤ 2 * k + 2 := by
    by_contra hcon
    have h1 : p ^ (2 * k + 2) ∣ m := (pow_dvd_pow p (by omega)).trans hmq
    have h2 : p ^ (2 * k + 2) ∣ i := (Nat.dvd_add_right h1).mp (hi ▸ hpt)
    have h3 := Nat.le_of_dvd (by omega) h2
    have h4 := hkpow (2 * k + 2) (by omega)
    omega
  have hsi : p ^ (v + 1) ∣ i := (Nat.dvd_add_right hmq).mp (hi ▸ ((pow_dvd_pow p hsN).trans hpt))
  obtain ⟨i', hi'⟩ := hsi
  have hps : 2 ^ (v + 1) ≤ p ^ (v + 1) := Nat.pow_le_pow_left hp2 _
  have hpos : 0 < p ^ (v + 1) := by positivity
  have hi'1 : 1 ≤ i' := by
    rcases Nat.eq_zero_or_pos i' with h | h
    · rw [h, mul_zero] at hi'
      omega
    · exact h
  have hle : p ^ (v + 1) ≤ i := by
    rw [hi']
    exact Nat.le_mul_of_pos_right _ (by omega)
  have htwo := (oma_lt2 (v + 1)).2
  have hi'k : i' ≤ k := by
    have : i' ≤ i := by
      rw [hi']
      exact Nat.le_mul_of_pos_left _ hpos
    omega
  have htq : t = p ^ (v + 1) * (q + i') := by rw [hi, ← heq, hi']; ring
  have e : q + q = 2 * q := by ring
  have key := padicValNat_choose' (p := p) (n := q) (k := q) (b := Nat.log p (2 * q) + 1)
    (by rw [e]; exact Nat.lt_succ_self _)
  rw [e] at key
  have hsub : Finset.Icc (k + 1) (k + v + 1) ⊆
      (Finset.Ico 1 (Nat.log p (2 * q) + 1)).filter (fun j => p ^ j ≤ q % p ^ j + q % p ^ j) := by
    intro j hj
    obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj
    have hjp := hkpow j hj1
    have hdj : p ^ j ∣ q + i' := by
      have h1 : p ^ (v + 1 + j) ∣ t := (pow_dvd_pow p (by omega)).trans hpt
      rw [htq, pow_add] at h1
      exact Nat.dvd_of_mul_dvd_mul_left hpos h1
    have hpj : 0 < p ^ j := by positivity
    have hr := Nat.mod_lt q hpj
    have hqd := Nat.div_add_mod q (p ^ j)
    have hdr : p ^ j ∣ q % p ^ j + i' := by
      have h1 : q + i' = p ^ j * (q / p ^ j) + (q % p ^ j + i') := by omega
      rw [h1] at hdj
      exact (Nat.dvd_add_right (dvd_mul_right _ _)).mp hdj
    obtain ⟨c, hc⟩ := hdr
    have hc1 : c < 2 := by
      by_contra h
      have := Nat.mul_le_mul_left (p ^ j) (show 2 ≤ c by omega)
      omega
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hc
      have h0 := (Nat.add_eq_zero_iff.mp hc).2
      rw [h0] at hi'1
      exact absurd hi'1 (by norm_num)
    have hc' : c = 1 := by omega
    rw [hc', mul_one] at hc
    have hcond : p ^ j ≤ q % p ^ j + q % p ^ j := by omega
    have hql : p ^ j ≤ 2 * q := by
      have := Nat.mod_le q (p ^ j)
      omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, ?_⟩, hcond⟩
    have := Nat.le_log_of_pow_le hp.one_lt hql
    omega
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc, ← key, ← Nat.centralBinom_eq_two_mul_choose, ← Nat.factorization_def _ hp,
    ← hv] at h
  omega
