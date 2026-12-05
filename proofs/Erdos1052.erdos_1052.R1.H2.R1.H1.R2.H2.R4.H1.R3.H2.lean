import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3
import Mathlib

private lemma two_mem_primeFactors_of_up {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hpos.ne'
  by_contra h2
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hgt
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hpm)
    have hge3 : 3 ≤ p := by have := hprime.two_le; omega
    have hfpos : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have hpow3 : 3 ≤ p ^ n.factorization p :=
      calc 3 ≤ p := hge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos hfpos
    rw [hp, Finset.prod_singleton] at hbal hself
    omega
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    have hq2 : q ≠ 2 := fun heq => h2 (heq ▸ hq)
    have hd_p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hd_q : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4 : 4 ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub
      rw [Finset.prod_pair hpq] at hpr
      exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hd_p hd_q).trans hpr
    have h2n : 2 ∣ n := by omega
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H1_R3.H2 := by

  intro n hn S hS P
  have hpos : 0 < n := hn.2
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h2mem := two_mem_primeFactors_of_up hn
  have h2ge1 : 1 ≤ n.factorization 2 :=
    Nat.prime_two.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors h2mem)
  have hf := congrArg (fun m : ℕ => m.factorization 2) hbal
  rw [Nat.factorization_prod (fun p _ => by omega : ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0),
    Finsupp.finset_sum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hpos.ne',
    Finsupp.add_apply, Nat.prime_two.factorization, Finsupp.single_eq_same] at hf
  have h2odd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro hd
    have h2p : 2 ∣ 2 ^ n.factorization 2 := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := (Nat.dvd_add_left h2p).mp hd
    omega
  have hsum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    rw [← Finset.add_sum_erase _ _ h2mem, h2odd, zero_add] at hf
    omega
  have hodd_v2 : ∀ p ∈ n.primeFactors.erase 2,
      1 ≤ (1 + p ^ n.factorization p).factorization 2 := by
    intro p hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
    obtain ⟨k, hk⟩ := (hprime.odd_of_ne_two hp2).pow
    exact Nat.prime_two.factorization_pos_of_dvd (by omega) ⟨k + 1, by rw [hk]; ring⟩
  have hS_sub : S ⊆ n.primeFactors.erase 2 := by
    intro z hz
    obtain ⟨hp, hz2, hzsq⟩ := (hS z).mp hz
    exact Finset.mem_erase.mpr ⟨hz2,
      Nat.mem_primeFactors.mpr ⟨hp, (dvd_pow_self z (by decide : 2 ≠ 0)).trans hzsq, hpos.ne'⟩⟩
  have hdisj_PS : Disjoint P S :=
    Finset.disjoint_left.mpr fun p hp => (Finset.mem_filter.mp hp).2.2
  have herase_eq : n.primeFactors.erase 2 = P ∪ S := by
    ext p
    simp only [Finset.mem_erase, Finset.mem_union, P, Finset.mem_filter]
    constructor
    · rintro ⟨hp2, hpm⟩
      by_cases hpS : p ∈ S
      · exact Or.inr hpS
      · exact Or.inl ⟨hpm, hp2, hpS⟩
    · rintro (⟨hpm, hp2, _⟩ | hpS)
      · exact ⟨hp2, hpm⟩
      · exact Finset.mem_erase.mp (hS_sub hpS)
  let P3 := P.filter (fun p => p % 4 = 3)
  have hP3_sub : P3 ⊆ P := Finset.filter_subset _ _
  have hP_split : P = P3 ∪ (P \ P3) := (Finset.union_sdiff_of_subset hP3_sub).symm
  have hdisj_P3 : Disjoint P3 (P \ P3) := Finset.disjoint_sdiff
  have hcard_P : P3.card + (P \ P3).card = P.card := by
    rw [← Finset.card_union_of_disjoint hdisj_P3, ← hP_split]
  have hsum_P3 : 2 * P3.card ≤ ∑ p ∈ P3, (1 + p ^ n.factorization p).factorization 2 := by
    calc 2 * P3.card = ∑ _p ∈ P3, 2 := by simp [mul_comm]
      _ ≤ ∑ p ∈ P3, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
          have hp4 : p % 4 = 3 := (Finset.mem_filter.mp hp).2
          have hpf := Finset.mem_filter.mp hpP
          have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpf.1
          have hf1 : n.factorization p = 1 := by
            have hge1 : 1 ≤ n.factorization p :=
              hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpf.1)
            by_contra hne1
            have hge2 : 2 ≤ n.factorization p := by omega
            have hsq : p ^ 2 ∣ n := (hprime.pow_dvd_iff_le_factorization hpos.ne').mpr hge2
            exact hpf.2.2 ((hS p).mpr ⟨hprime, hpf.2.1, hsq⟩)
          rw [hf1, pow_one]
          exact (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by omega)
  have hsum_Prest : (P \ P3).card ≤ ∑ p ∈ P \ P3, (1 + p ^ n.factorization p).factorization 2 := by
    calc (P \ P3).card = ∑ _p ∈ P \ P3, 1 := by simp
      _ ≤ ∑ p ∈ P \ P3, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact hodd_v2 p (herase_eq ▸ Finset.mem_union_left S (Finset.mem_sdiff.mp hp).1)
  have hsum_S : S.card ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
    calc S.card = ∑ _p ∈ S, 1 := by simp
      _ ≤ ∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2 := by
          apply Finset.sum_le_sum
          intro p hp
          exact hodd_v2 p (hS_sub hp)
  have hP_tot : ∑ p ∈ P, (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ P3, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ P \ P3, (1 + p ^ n.factorization p).factorization 2) := by
    rw [← Finset.sum_sdiff hP3_sub, add_comm]
  have htot : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      (∑ p ∈ P3, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ P \ P3, (1 + p ^ n.factorization p).factorization 2) +
      (∑ p ∈ S, (1 + p ^ n.factorization p).factorization 2) := by
    rw [herase_eq, Finset.sum_union hdisj_PS, hP_tot]
  change P3.card + P.card + S.card ≤ n.factorization 2 + 1
  omega
