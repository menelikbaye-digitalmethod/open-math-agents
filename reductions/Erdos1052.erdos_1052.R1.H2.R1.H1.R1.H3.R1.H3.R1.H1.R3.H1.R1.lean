import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3
import Mathlib

/-! The simple distinguished q has exactly one supplying component. LTE excludes q from its exponent; the even exponent forces q = 5 or 29 mod 36. Splitting the seed from an odd repeated supplier also localizes the required mod-three seed in S. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
theorem unique_source {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq1 : n.factorization q = 1) (hd : q ∣ 1+p^n.factorization p) :
    ∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1+r^n.factorization r := by
  intro r hr hne hrd
  have sub : ({r,p} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hr
    · exact hp
  have hprod := Finset.prod_dvd_prod_of_subset ({r,p} : Finset ℕ) n.primeFactors
    (fun t : ℕ => 1+t^n.factorization t) sub
  rw [Finset.prod_pair hne,prod_eq_two_mul hn] at hprod
  have hdiv : q^2 ∣ 2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul hrd hd).trans hprod
  have h := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp
    (((Nat.coprime_primes hq Nat.prime_two).2 hq2).pow_left 2 |>.dvd_of_dvd_mul_left hdiv)
  omega

theorem no_q_in_exponent {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq1 : n.factorization q = 1) (hd : q ∣ 1+p^n.factorization p) :
    ¬ q ∣ n.factorization p := by
  letI : Fact q.Prime := ⟨hq⟩
  have hc : 1+p^n.factorization p ∣ 2*n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem _ hp
  have hsq : ¬ q^2 ∣ 1+p^n.factorization p := by
    intro h
    have h' := (hq.pow_dvd_iff_le_factorization hn.2.ne').mp
      (((Nat.coprime_primes hq Nat.prime_two).2 hq2).pow_left 2 |>.dvd_of_dvd_mul_left (h.trans hc))
    omega
  rintro ⟨u,hu⟩
  rw [hu,Nat.mul_comm q u,pow_mul,Nat.add_comm] at hd hsq
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  rw [ZMod.pow_card] at hz
  have hy : q ∣ p^u+1 := (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; exact hz)
  have hy0 : ¬ q ∣ p^u := by
    intro h
    have := Nat.dvd_sub hy h
    rw [Nat.add_sub_cancel_left] at this
    exact hq.not_dvd_one this
  have ho := hq.odd_of_ne_two hq2
  have ht := padicValNat.pow_add_pow ho hy hy0 ho
  rw [one_pow,padicValNat.self hq.one_lt] at ht
  have hpos := (dvd_iff_padicValNat_ne_zero (p := q) (Nat.succ_ne_zero (p^u))).mp hy
  have hh : 2 ≤ padicValNat q ((p^u)^q+1) := by rw [ht]; exact Nat.succ_le_succ (Nat.one_le_iff_ne_zero.mpr hpos)
  exact hsq ((padicValNat_dvd_iff_le (Nat.succ_ne_zero _)).mpr hh)

theorem seed_or_repeat {n p q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ r, r ∈ S ↔ r.Prime ∧ r ≠ 2 ∧ r^2 ∣ n)
    (hp : p ∈ n.primeFactors) (hq : q.Prime) (hq2 : q ≠ 2)
    (hq1 : n.factorization q = 1) (hd : q ∣ 1+p^n.factorization p)
    (he : n.factorization p % 2 = 0) :
    (p = 2 ∧ q ∣ 2^padicValNat 2 n+1 ∧ ¬ q ∣ padicValNat 2 n) ∨
    (p ∈ S ∧ ¬ q ∣ 2^padicValNat 2 n+1 ∧ ¬ q ∣ n.factorization p) := by
  have hne := no_q_in_exponent hn hp hq hq2 hq1 hd
  by_cases hp2 : p = 2
  · subst p
    rw [Nat.factorization_def n Nat.prime_two] at hd hne
    exact Or.inl ⟨rfl,by simpa [Nat.add_comm] using hd,hne⟩
  · right
    have pp := Nat.prime_of_mem_primeFactors hp
    have hpos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    have hs : p ∈ S := (hS p).2 ⟨pp,hp2,(pp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩
    refine ⟨hs,?_,hne⟩
    intro hd2
    rw [← Nat.factorization_def n Nat.prime_two] at hd2
    have h2pos : 0 < n.factorization 2 := by
      by_contra! h
      rw [show n.factorization 2 = 0 by omega,pow_zero] at hd2
      exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (by simpa using hd2))
    have h2mem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_two,Nat.dvd_of_factorization_pos h2pos.ne',hn.2.ne'⟩
    exact unique_source hn hp hq hq2 hq1 hd 2 h2mem (Ne.symm hp2) (by simpa [Nat.add_comm] using hd2)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q % 36 = 5 ∨ q % 36 = 29) ∧
      q ∣ 2^padicValNat 2 n+1 ∧ ¬ q ∣ padicValNat 2 n ∧
      (∀ t : ℕ, 2^t ∣ padicValNat 2 n → 2^(t+1) ∣ q-1) ∧
      (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ q ∣ 1+r^n.factorization r)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (q % 36 = 5 ∨ q % 36 = 29) ∧
      ¬ q ∣ 2^padicValNat 2 n+1 ∧
      (∃ c ∈ S, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2^padicValNat 2 n+1) ∧
      (∃ p ∈ S, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 0 ∧
        ¬ q ∣ n.factorization p ∧ (∀ t : ℕ, 2^t ∣ n.factorization p → 2^(t+1) ∣ q-1) ∧
        ∀ r ∈ n.primeFactors, r ≠ p → ¬ q ∣ 1+r^n.factorization r)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3.H1 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B,?_⟩
  intro n hn S hS hcard hnot hthree heven hq hrepeat
  rcases hq with ⟨q,hqm,hq3,hq9,hq1,hu,hc,hall,h17,h65537,hpar,p,hpm,hpq,hpd,hpe,hpo⟩
  have qp := Nat.prime_of_mem_primeFactors hqm
  have q2 : q ≠ 2 := by
    intro h; subst q
    rw [Nat.factorization_def n Nat.prime_two] at hq1
    omega
  have h4 : 4 ∣ q-1 := by
    simpa using hpo 1 (by simpa using (Nat.dvd_of_mod_eq_zero hpe))
  have hqge := qp.two_le
  have hmod4 : q % 4 = 1 := by omega
  have hres : q % 36 = 5 ∨ q % 36 = 29 := by omega
  rcases seed_or_repeat hn hS hpm qp q2 hq1 hpd hpe with ⟨hp2,hsd,hno⟩ | ⟨hpS,hnseed,hno⟩
  · subst p
    have ho : ∀ t : ℕ, 2^t ∣ padicValNat 2 n → 2^(t+1) ∣ q-1 := by
      simpa only [Nat.factorization_def n Nat.prime_two] using hpo
    have hsource := unique_source hn hpm qp q2 hq1 hpd
    exact (hA n hn S hS hcard hnot hthree heven
      ⟨q,hqm,hq3,hq9,hq1,hu,hc,hall,h17,h65537,hpar,hres,hsd,hno,ho,hsource⟩ hrepeat).trans (le_max_left _ _)
  · obtain ⟨c,cp,c3,cd,hcq⟩ := hc
    have hcS : c ∈ S := hcq.resolve_left (fun heq => hnseed (by simpa [heq] using cd))
    have hsource := unique_source hn hpm qp q2 hq1 hpd
    exact (hB n hn S hS hcard hnot hthree heven
      ⟨q,hqm,hq3,hq9,hq1,hu,⟨c,cp,c3,cd,hcq⟩,hall,h17,h65537,hpar,hres,hnseed,
        ⟨c,hcS,cp,c3,cd⟩,⟨p,hpS,hpq,hpd,hpe,hno,hpo,hsource⟩⟩ hrepeat).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H1_R1
