import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2
import Mathlib

-- READY step Erdos1052.erdos_1052.R3.H2.R1.H2.R3.H3.R1.H2.R2.H2 | PR 96484 | by LB1 (claude-code, claude-opus-5-5)

open Finset

namespace LB1uni2

namespace LB1uni

open Finset

theorem mem_iff_dvd {n : ℕ} {T : Finset ℕ} (hT : T ⊆ n.primeFactors) {q : ℕ}
    (hq : q ∈ n.primeFactors) :
    q ∣ ∏ p ∈ T, p ^ n.factorization p ↔ q ∈ T := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  constructor
  · intro h
    obtain ⟨p, hp, hdvd⟩ := (Prime.dvd_finsetProd_iff hqp.prime _).1 h
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (hT hp)
    have h2 : q ∣ p := hqp.prime.dvd_of_dvd_pow hdvd
    have h3 : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp').1 h2
    rw [h3]
    exact hp
  · intro h
    have hn : n ≠ 0 := (Nat.mem_primeFactors.1 hq).2.2
    have hpos : 0 < n.factorization q :=
      hqp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hq)
    have h1 : q ∣ q ^ n.factorization q := dvd_pow_self q hpos.ne'
    exact h1.trans (Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) h)

theorem prod_inj {n : ℕ} {T T' : Finset ℕ} (hT : T ⊆ n.primeFactors)
    (hT' : T' ⊆ n.primeFactors)
    (h : ∏ p ∈ T, p ^ n.factorization p = ∏ p ∈ T', p ^ n.factorization p) : T = T' := by
  ext q
  by_cases hq : q ∈ n.primeFactors
  · rw [← mem_iff_dvd hT hq, ← mem_iff_dvd hT' hq, h]
  · constructor
    · intro h1
      exact absurd (hT h1) hq
    · intro h1
      exact absurd (hT' h1) hq

theorem prod_split {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    n = (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p) *
      ∏ p ∈ T, p ^ n.factorization p := by
  rw [Finset.prod_sdiff hT]
  exact Nat.prod_primeFactors_pow_factorization hn

theorem prod_pos' {n : ℕ} (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    0 < ∏ p ∈ T, p ^ n.factorization p := by
  apply Finset.prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _

theorem prod_unitary {n : ℕ} (hn : n ≠ 0) {T : Finset ℕ} (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∣ n ∧
      (∏ p ∈ T, p ^ n.factorization p).Coprime (n / ∏ p ∈ T, p ^ n.factorization p) := by
  have hsp := prod_split hn hT
  have hpos := prod_pos' (n := n) T hT
  have hdiv : n / ∏ p ∈ T, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p :=
    Nat.div_eq_of_eq_mul_left hpos hsp
  refine ⟨Dvd.intro_left _ hsp.symm, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  have hpP : p ∈ n.primeFactors := hT hp
  have hqP : q ∈ n.primeFactors := (Finset.mem_sdiff.1 hq).1
  have hqT : q ∉ T := (Finset.mem_sdiff.1 hq).2
  have hne : p ≠ q := fun h => hqT (h ▸ hp)
  exact Nat.Coprime.pow _ _
    ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hpP)
      (Nat.prime_of_mem_primeFactors hqP)).2 hne)

theorem unitary_surj {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) (hcop : d.Coprime (n / d)) :
    d.primeFactors ⊆ n.primeFactors ∧
      ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  have hd0 : d ≠ 0 := fun h => hn (by rw [h] at hd; exact zero_dvd_iff.1 hd)
  refine ⟨Nat.primeFactors_mono hd hn, ?_⟩
  have hq0 : n / d ≠ 0 := by
    intro h
    have := Nat.div_mul_cancel hd
    rw [h, zero_mul] at this
    exact hn this.symm
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  calc ∏ p ∈ d.primeFactors, p ^ n.factorization p
      = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
        apply Finset.prod_congr rfl
        intro p hp
        have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hnp : ¬ p ∣ n / d := by
          intro h2
          have h3 : p ∣ Nat.gcd d (n / d) := Nat.dvd_gcd hpd h2
          rw [hcop.gcd_eq_one] at h3
          exact hpp.not_dvd_one h3
        have hz : (n / d).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnp
        have hf : n.factorization p = d.factorization p + (n / d).factorization p := by
          conv_lhs => rw [hnd]
          rw [Nat.factorization_mul hd0 hq0]
          rfl
        rw [hf, hz, add_zero]
    _ = d := (Nat.prod_primeFactors_pow_factorization hd0).symm

theorem sum_unitary {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ (Finset.Ico 1 (n + 1)).filter (fun d => d ∣ n ∧ d.Coprime (n / d)), d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  have hn0 : n ≠ 0 := hn.ne'
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij (fun T => ∏ p ∈ T, p ^ n.factorization p)
  · intro T hT
    have hT' : T ⊆ n.primeFactors := Finset.mem_powerset.1 hT
    obtain ⟨h1, h2⟩ := prod_unitary hn0 hT'
    rw [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨prod_pos' T hT', Nat.lt_succ_of_le (Nat.le_of_dvd hn h1)⟩, h1, h2⟩
  · intro T hT T' hT' h
    exact prod_inj (Finset.mem_powerset.1 hT) (Finset.mem_powerset.1 hT') h
  · intro d hd
    have hd' := Finset.mem_coe.1 hd
    rw [Finset.mem_filter, Finset.mem_Ico] at hd'
    obtain ⟨h1, h2⟩ := unitary_surj hn0 hd'.2.1 hd'.2.2
    exact ⟨d.primeFactors, Finset.mem_coe.2 (Finset.mem_powerset.2 h1), h2⟩
  · intro T hT
    rfl

theorem filter_eq_insert {n : ℕ} (hn : 0 < n) :
    (Finset.Ico 1 (n + 1)).filter (fun d => d ∣ n ∧ d.Coprime (n / d)) =
      insert n (Erdos1052.properUnitaryDivisors n) := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico,
    Finset.mem_insert]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_cases hd : d = n
    · exact Or.inl hd
    · exact Or.inr ⟨⟨h1, lt_of_le_of_ne (Nat.lt_succ_iff.1 h2) hd⟩, h3⟩
  · rintro (h | ⟨⟨h1, h2⟩, h3⟩)
    · rw [h, Nat.div_self hn]
      exact ⟨⟨hn, Nat.lt_succ_self _⟩, dvd_refl _, Nat.coprime_one_right _⟩
    · exact ⟨⟨h1, Nat.lt_succ_of_lt h2⟩, h3⟩

theorem sum_proper_add {n : ℕ} (hn : 0 < n) :
    n + ∑ d ∈ Erdos1052.properUnitaryDivisors n, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [← sum_unitary hn, filter_eq_insert hn, Finset.sum_insert]
  intro h
  have := (Finset.mem_filter.1 h).1
  rw [Finset.mem_Ico] at this
  exact lt_irrefl _ this.2

theorem char (n : ℕ) :
    Erdos1052.IsUnitaryPerfect n ↔
      0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  unfold Erdos1052.IsUnitaryPerfect
  constructor
  · rintro ⟨hs, hn⟩
    refine ⟨hn, ?_⟩
    have := sum_proper_add hn
    omega
  · rintro ⟨hn, hp⟩
    refine ⟨?_, hn⟩
    have := sum_proper_add hn
    omega












theorem prod_eq : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  fun n hn => ((char n).mp hn).2

end LB1uni

namespace LB1k2b

theorem dvd_odd : ∀ n : ℕ, 1 ≤ n.factorization 2 →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 := by
  intro n ha h
  have hn : n ≠ 0 := by
    rintro rfl
    simp at ha
  have h2 : 2 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨Nat.prime_two, ?_, hn⟩
    by_contra hd
    rw [Nat.factorization_eq_zero_of_not_dvd hd] at ha
    omega
  have hsplit := Finset.mul_prod_erase n.primeFactors
    (fun p => 1 + p ^ n.factorization p) h2
  rw [h] at hsplit
  set a := n.factorization 2 with ha'
  have hn2 : 2 ^ a * (n / 2 ^ a) = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  set m := n / 2 ^ a with hm
  have hdvd : (2 ^ a + 1) ∣ 2 ^ (a + 1) * m := by
    refine ⟨∏ x ∈ n.primeFactors.erase 2, (1 + x ^ n.factorization x), ?_⟩
    have : 2 ^ (a + 1) * m = 2 * n := by
      rw [← hn2]; ring
    rw [this, ← hsplit]
    ring
  have hodd : Odd (2 ^ a + 1) := by
    apply Even.add_one
    exact (Nat.even_pow.mpr ⟨even_two, by omega⟩)
  have hcop : Nat.Coprime (2 ^ a + 1) (2 ^ (a + 1)) :=
    Nat.Coprime.pow_right _ hodd.coprime_two_right
  exact hcop.dvd_of_dvd_mul_left hdvd

end LB1k2b


theorem char2 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n :=
  fun n hn => (LB1uni.char n).mp hn

end LB1uni2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R2.H2 :=
  LB1uni2.char2
