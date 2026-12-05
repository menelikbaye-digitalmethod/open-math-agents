import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2

private theorem sigma_power_two_times {a c : ℕ} (ha : 0 < a) (hc : Odd c) (hc0 : c ≠ 0) :
    (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) =
      (2^a+1)*(∏ p ∈ c.primeFactors, (1+p^c.factorization p)) := by
  have hb : (2:ℕ)^a ≠ 0 := pow_ne_zero _ (by decide)
  have h2c : ¬2 ∣ c := by obtain ⟨i,hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2^a*c).factorization p =
      (if 2=p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0,Nat.prime_two.factorization_pow]
    simp [Finsupp.single_apply,eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0,Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union,Finset.prod_insert h2,hfac]
  simp only [if_true,h2val,add_zero,Nat.add_comm 1 (2^a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private theorem prod_val (S : Finset ℕ) (hp : ∀ q ∈ S, q.Prime) (p : ℕ) :
    (∏ q ∈ S, q).factorization p ≤ 1 := by
  rw [Nat.factorization_prod (fun q hq => (hp q hq).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun q hq => by rw [(hp q hq).factorization, Finsupp.single_apply])]
  rw [Finset.sum_ite_eq']
  split_ifs <;> omega

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R1_H3_R1_H1_R2.H1 := by
  intro a c S hc ha hp bal q hq h2 hqc hd
  rw [sigma_power_two_times ha hc hc.pos.ne'] at bal
  have hdvd : q*q ∣ (2*(2^a*c)) * ∏ p ∈ S, p := by
    rw [← bal]; exact Dvd.dvd.mul_right hd _
  have cop1 : Nat.Coprime q (2*(2^a*c)) := by
    apply (Nat.Prime.coprime_iff_not_dvd hq).mpr
    intro h
    rcases (Nat.Prime.dvd_mul hq).mp h with h | h
    · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    · rcases (Nat.Prime.dvd_mul hq).mp h with h | h
      · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h))
      · exact hqc h
  have cop : Nat.Coprime (q*q) (2*(2^a*c)) := Nat.Coprime.mul_left cop1 cop1
  have hdvd' : q^2 ∣ ∏ p ∈ S, p := by
    rw [pow_two]; exact cop.dvd_of_dvd_mul_left hdvd
  have hne : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun p h => (hp p h).ne_zero)
  have := (hq.pow_dvd_iff_le_factorization hne).mp hdvd'
  have := prod_val S hp q
  omega
