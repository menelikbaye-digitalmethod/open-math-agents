import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1.H3: hypothesis H3 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R3.H1.R1.H3.R1
-- Credit: @shtorin
-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect and sum_udiv_eq_prod of
-- reduction Erdos1052.erdos_1052.R1 (credit: adammcarter); v2_lower adapts Desk5R62905H3.v2_lower from
-- proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H1.R2.H3.lean.

namespace OMA.C2Erdos1052H3

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem v2_lower {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 1 ≤ e) :
    1 + (if e = 1 ∧ p % 4 = 3 then 1 else 0) + (if e = 1 ∧ p % 8 = 7 then 1 else 0) ≤
      (1 + p ^ e).factorization 2 := by
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have key : ∀ k, 2 ^ k ∣ 1 + p ^ e → k ≤ (1 + p ^ e).factorization 2 := fun k hk =>
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp hk
  have k1 : 1 ≤ (1 + p ^ e).factorization 2 := by
    obtain ⟨k, hk⟩ := (hp.odd_of_ne_two hp2).pow (n := e)
    exact key 1 ⟨k + 1, by omega⟩
  have k2 : e = 1 → p % 4 = 3 → 2 ≤ (1 + p ^ e).factorization 2 := by
    rintro rfl h4
    exact key 2 (Nat.dvd_of_mod_eq_zero (by rw [pow_one]; norm_num; omega))
  have k3 : e = 1 → p % 8 = 7 → 3 ≤ (1 + p ^ e).factorization 2 := by
    rintro rfl h8
    exact key 3 (Nat.dvd_of_mod_eq_zero (by rw [pow_one]; norm_num; omega))
  split_ifs with ha hb hb
  · have := k3 hb.1 hb.2; omega
  · have := k2 ha.1 ha.2; omega
  · exact absurd ⟨hb.1, by omega⟩ ha
  · omega

theorem odd_prod_rat {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors) :
    ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
      2 * (2 : ℚ) ^ padicValNat 2 n / ((2 : ℚ) ^ padicValNat 2 n + 1) := by
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq_two_mul hn
  have hself : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
    (Nat.factorization_prod_pow_eq_self hn0)
  have hall : ∏ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = 2 := by
    have hterm : ∀ p ∈ n.primeFactors, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) =
        ((1 + p ^ n.factorization p : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
      intro p hp
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
      push_cast
      field_simp
      ring
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hnum : ∏ p ∈ n.primeFactors, ((1 + p ^ n.factorization p : ℕ) : ℚ) = 2 * (n : ℚ) := by
      exact_mod_cast hprod
    have hden : ∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℚ) = (n : ℚ) := by
      exact_mod_cast hself
    rw [hnum, hden]
    have hnQ : (n : ℚ) ≠ 0 := by exact_mod_cast hn0
    field_simp
  rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two] at hall
  generalize ∏ p ∈ n.primeFactors.erase 2, (1 + (1 : ℚ) / (p : ℚ) ^ n.factorization p) = X at hall ⊢
  have ht : (0 : ℚ) < (2 : ℚ) ^ padicValNat 2 n := by positivity
  push_cast at hall
  rw [eq_div_iff (by linarith)]
  field_simp at hall
  linarith

theorem part_b {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∈ n.primeFactors) :
    ∀ q ∈ n.primeFactors.erase 2,
      q ^ n.factorization q ∣ (1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r) := by
  intro q hq
  have hn0 : n ≠ 0 := hn.2.ne'
  have hprod := prod_eq_two_mul hn
  rw [← Finset.mul_prod_erase _ _ h2, Nat.factorization_def n Nat.prime_two,
    ← Finset.mul_prod_erase _ _ hq] at hprod
  have hdvd : q ^ n.factorization q ∣ (1 + q ^ n.factorization q) *
      ((1 + 2 ^ padicValNat 2 n) *
        ∏ r ∈ (n.primeFactors.erase 2).erase q, (1 + r ^ n.factorization r)) := by
    have : q ^ n.factorization q ∣ 2 * n :=
      (Nat.ordProj_dvd n q).trans (dvd_mul_left n 2)
    rw [← hprod] at this
    convert this using 1
    ring
  have hcop : Nat.Coprime (q ^ n.factorization q) (1 + q ^ n.factorization q) := by
    simp
  exact hcop.dvd_of_dvd_mul_left hdvd

theorem part_c {n : ℕ}
    (hsum : padicValNat 2 n + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2) :
    (n.primeFactors.erase 2).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 4 = 3)).card +
      ((n.primeFactors.erase 2).filter (fun p => n.factorization p = 1 ∧ p % 8 = 7)).card ≤
      padicValNat 2 n + 1 := by
  rw [hsum, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  have hpf := Finset.mem_of_mem_erase hp
  have hpp := Nat.prime_of_mem_primeFactors hpf
  have he : 1 ≤ n.factorization p :=
    hpp.factorization_pos_of_dvd (Nat.mem_primeFactors.mp hpf).2.2 (Nat.dvd_of_mem_primeFactors hpf)
  exact v2_lower hpp (Finset.ne_of_mem_erase hp) he

end OMA.C2Erdos1052H3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R3_H1_R1_H3_R1.H3 := by
  intro n hn S _ _ _ ha _ _ hsum _ _ _ _
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_of_one_le_padicValNat ha, hn.2.ne'⟩
  exact ⟨OMA.C2Erdos1052H3.odd_prod_rat hn h2, OMA.C2Erdos1052H3.part_b hn h2,
    OMA.C2Erdos1052H3.part_c hsum⟩
