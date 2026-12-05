import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H2.R1.H2.R1.H1.R3
-- Credit: @shtorin
-- Uses the merged unitary divisor-sum lemmas sum_udiv_of_isUnitaryPerfect, sum_udiv_eq_prod and
-- prod_primeFactors_pow_self of reduction Erdos1052.erdos_1052.R1 (credit: adammcarter); the evenness
-- argument follows the merged proof of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R3.H3.R2.H1 (credit: weed1231).
-- H1 := ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →     1 ≤ n.factorization 2 ∧ S ⊆ n.primeFactors.erase 2 ∧     (∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 = n.factorization 2 + 1) ∧     (n.primeFactors.erase 2).card +       ((n.primeFactors.erase 2).filter (fun p => p % 4 = 3 ∧ Odd (n.factorization p))).card ≤       n.factorization 2 + 1

namespace OMA.Shtorin1052TwoAdic

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hs⟩ := OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_of_isUnitaryPerfect h
  rw [← OMA.R_Erdos1052_erdos_1052_R1.sum_udiv_eq_prod hpos.ne']
  exact hs

theorem padic_pos {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : 0 < padicValNat 2 n := by
  have hprod := prod_eq_two_mul hn
  have hn0 : n ≠ 0 := hn.2.ne'
  have hself := OMA.R_Erdos1052_erdos_1052_R1.prod_primeFactors_pow_self hn0
  by_contra ha
  have hodd : ¬ 2 ∣ n := by
    intro h
    have := one_le_padicValNat_of_dvd hn0 h
    omega
  have hev : ∀ p ∈ n.primeFactors, 2 ∣ 1 + p ^ n.factorization p := by
    intro p hp
    have hp2 : ¬ 2 ∣ p := fun h => hodd (h.trans (Nat.dvd_of_mem_primeFactors hp))
    have hpo : Odd p := Nat.odd_iff.mpr (by omega)
    obtain ⟨k, hk⟩ := hpo.pow (n := n.factorization p)
    exact ⟨k + 1, by omega⟩
  have hconst : ∏ _p ∈ n.primeFactors, (2 : ℕ) = 2 ^ n.primeFactors.card := Finset.prod_const 2
  have hdvd : 2 ^ n.primeFactors.card ∣ 2 * n := by
    rw [← hconst, ← hprod]
    exact Finset.prod_dvd_prod_of_dvd _ _ hev
  rcases Nat.lt_or_ge n.primeFactors.card 2 with hc | hc
  · rcases (show n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 by omega) with hc0 | hc1
    · rw [Finset.card_eq_zero.mp hc0, Finset.prod_empty] at hprod
      omega
    · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hc1
      rw [hp, Finset.prod_singleton] at hprod hself
      rw [hself] at hprod
      have h1 : n = 1 := by omega
      rw [h1, Nat.primeFactors_one] at hp
      exact (Finset.singleton_ne_empty p) hp.symm
  · have h4 : 2 ^ 2 ∣ 2 * n := (pow_dvd_pow 2 hc).trans hdvd
    norm_num at h4
    omega

/-- For an odd prime `p`, `1 + p ^ e` is even. -/
theorem one_le_v2 {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    1 ≤ (1 + p ^ e).factorization 2 := by
  have hpo : Odd p := hp.odd_of_ne_two hp2
  obtain ⟨k, hk⟩ := hpo.pow (n := e)
  have hd : 2 ^ 1 ∣ 1 + p ^ e := ⟨k + 1, by omega⟩
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hd

/-- For `p ≡ 3 (mod 4)` and odd `e`, `4 ∣ 1 + p ^ e`. -/
theorem two_le_v2 {p e : ℕ} (hp4 : p % 4 = 3) (he : Odd e) :
    2 ≤ (1 + p ^ e).factorization 2 := by
  obtain ⟨k, rfl⟩ := he
  have hmod : p ^ (2 * k + 1) % 4 = 3 := by
    have h2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, hp4]
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, one_pow, hp4]
    norm_num
  have hd : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by
    norm_num
    omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp hd

end OMA.Shtorin1052TwoAdic

open OMA.Shtorin1052TwoAdic in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R3.H1 := by
  intro n hn S hS _hS2
  have hn0 : n ≠ 0 := hn.2.ne'
  have ha : 1 ≤ n.factorization 2 := by
    rw [Nat.factorization_def n Nat.prime_two]
    exact padic_pos hn
  have h2mem : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
      (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two hn0).mpr ha, hn0⟩
  -- The 2-adic valuation of the odd part of the product.
  have hsum : ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 =
      n.factorization 2 + 1 := by
    have hprod := prod_eq_two_mul hn
    rw [← Finset.mul_prod_erase _ _ h2mem] at hprod
    have hne : ∀ p ∈ n.primeFactors.erase 2, 1 + p ^ n.factorization p ≠ 0 := by
      intro p _; omega
    have hodd : (1 + 2 ^ n.factorization 2).factorization 2 = 0 := by
      apply Nat.factorization_eq_zero_of_not_dvd
      rw [Nat.dvd_add_left (dvd_pow_self 2 (by omega))]
      norm_num
    have hv := congrArg (fun m => m.factorization 2) hprod
    rw [Nat.factorization_mul (by positivity) (Finset.prod_ne_zero_iff.mpr hne),
      Nat.factorization_prod hne, Nat.factorization_mul (by norm_num) hn0] at hv
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_finset_sum, Finset.sum_apply,
      hodd, Nat.Prime.factorization_self Nat.prime_two] at hv
    omega
  refine ⟨ha, ?_, hsum, ?_⟩
  · intro p hpS
    obtain ⟨hp, hp2, hpn⟩ := (hS p).mp hpS
    exact Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hp, (dvd_pow_self p (by norm_num)).trans hpn, hn0⟩⟩
  · rw [← hsum, Finset.card_eq_sum_ones, Finset.card_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpf
    split_ifs with hc
    · exact two_le_v2 hc.1 hc.2
    · simpa using one_le_v2 (e := n.factorization p) hpp hp2
