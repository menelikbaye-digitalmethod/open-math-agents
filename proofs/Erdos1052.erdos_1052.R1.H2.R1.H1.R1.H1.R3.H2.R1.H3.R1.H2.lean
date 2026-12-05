import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H3_R1

private lemma two_mem_pf {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  by_contra h2
  have hndvd : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hpos.ne'⟩)
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    rw [add_comm, ← even_iff_two_dvd]
    exact ((hpp.odd_of_ne_two hp2).pow).add_one
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hprod, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle := (padicValNat_dvd_iff_le (by omega : 2 * n ≠ 0)).mp hdvd
  rw [padicValNat.mul (by norm_num) hpos.ne', padicValNat_self, padicValNat.eq_zero_of_not_dvd hndvd] at hle
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : n.primeFactors.card ≤ 1) with hc0 | hc1
  · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod; omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
    have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
    rw [hp, Finset.prod_singleton] at hprod hself
    have hpmem : p ∈ n.primeFactors := by simp [hp]
    have hpp := Nat.prime_of_mem_primeFactors hpmem
    have hfac : 1 ≤ n.factorization p :=
      (hpp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hpmem)
    have hpow : 2 ≤ p ^ n.factorization p :=
      hpp.two_le.trans ((pow_one p).symm.le.trans (Nat.pow_le_pow_right hpp.pos hfac))
    omega

private lemma split_facts {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (1 + 2 ^ padicValNat 2 n ∣ n / 2 ^ padicValNat 2 n ∧
    padicValNat 2 n + 1 = ∑ p ∈ n.primeFactors.erase 2, padicValNat 2 (1 + p ^ n.factorization p) ∧
    (∀ q ∈ n.primeFactors.erase 2, ∀ r : ℕ, r.Prime → r ≠ 2 →
      r ∣ 1 + q ^ n.factorization q → r ∈ n.primeFactors.erase 2 ∧ r ≠ q)) := by
  have hpos : 0 < n := hn.2
  have hprod := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2mem := two_mem_pf hn
  have hfac2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsplit : (1 + 2 ^ padicValNat 2 n) *
      ∏ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hfac2, Finset.mul_prod_erase n.primeFactors (fun p => 1 + p ^ n.factorization p) h2mem, hprod]
  have h2dvd : 2 ∣ n := Nat.dvd_of_mem_primeFactors h2mem
  have hvpos : 1 ≤ padicValNat 2 n := by
    rw [← hfac2]; exact (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp h2dvd
  have hndvd_ferm : ¬ 2 ∣ 1 + 2 ^ padicValNat 2 n := by
    have h2p : 2 ∣ 2 ^ padicValNat 2 n := dvd_pow_self 2 (by omega)
    intro hd; have : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd; omega
  refine ⟨?_, ?_, ?_⟩
  · have h2pow : 2 ^ padicValNat 2 n ∣ n := pow_padicValNat_dvd
    have heq : 2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) = 2 * n := by
      rw [pow_succ, Nat.mul_comm (2 ^ padicValNat 2 n) 2, Nat.mul_assoc, Nat.mul_div_cancel' h2pow]
    have hdvd : 1 + 2 ^ padicValNat 2 n ∣
        2 ^ (padicValNat 2 n + 1) * (n / 2 ^ padicValNat 2 n) := by
      rw [heq, ← hsplit]; exact dvd_mul_right _ _
    have hcop2 : Nat.Coprime (1 + 2 ^ padicValNat 2 n) 2 :=
      ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hndvd_ferm).symm
    exact (hcop2.pow_right (padicValNat 2 n + 1)).dvd_of_dvd_mul_left hdvd
  · have hv := congrArg (fun m : ℕ => m.factorization 2) hprod
    rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self,
      ← Finset.add_sum_erase n.primeFactors (fun p => (1 + p ^ n.factorization p).factorization 2) h2mem] at hv
    have hodd2 : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      rw [hfac2]; exact Nat.factorization_eq_zero_of_not_dvd hndvd_ferm
    rw [hodd2, zero_add, hfac2] at hv
    have hbal : padicValNat 2 n + 1 =
        ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 := by omega
    rw [hbal]
    exact Finset.sum_congr rfl (fun p _ => Nat.factorization_def _ Nat.prime_two)
  · intro q hq r hr hr2 hrdvd
    have hqm : q ∈ n.primeFactors := Finset.mem_of_mem_erase hq
    have hq2n : 1 + q ^ n.factorization q ∣ 2 * n := by
      rw [← hprod]; exact Finset.dvd_prod_of_mem (fun p => 1 + p ^ n.factorization p) hqm
    have hr2n : r ∣ 2 * n := hrdvd.trans hq2n
    have hrn : r ∣ n := by
      rcases (Nat.Prime.dvd_mul hr).mp hr2n with h | h
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h) hr2
      · exact h
    refine ⟨Finset.mem_erase.mpr ⟨hr2, Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩⟩, ?_⟩
    intro hrq
    rw [hrq] at hrdvd
    have hqp := Nat.prime_of_mem_primeFactors hqm
    have he : 1 ≤ n.factorization q :=
      (hqp.dvd_iff_one_le_factorization hpos.ne').mp (Nat.dvd_of_mem_primeFactors hqm)
    have hqpow : q ∣ q ^ n.factorization q := dvd_pow_self q (by omega)
    have h1 : q ∣ 1 := (Nat.dvd_add_left hqpow).mp hrdvd
    have := Nat.le_of_dvd one_pos h1
    have := hqp.two_le
    omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R3_H2_R1_H3_R1.H2 := by
  intro n hn
  intros
  exact split_facts hn
