import OMAReductions.R_OeisA1599_eq_one_of_odd_of_a_R1
import Mathlib

-- Reduction OeisA1599.eq_one_of_odd_of_a.R1.H2.R2 of step OeisA1599.eq_one_of_odd_of_a.R1.H2
-- Credit: @Alewawa

namespace OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2

open ArithmeticFunction

private lemma odd_of_mem_primeFactors {n p : ℕ} (ho : Odd n) (hp : p ∈ n.primeFactors) :
    Odd p := by
  obtain ⟨k, hk⟩ := Nat.dvd_of_mem_primeFactors hp
  rw [hk] at ho
  exact (Nat.odd_mul.mp ho).1

private lemma odd_squarefree_eq_one {n : ℕ} (ha : OeisA1599.A n)
    (ho : Odd n) (hs : Squarefree n) : n = 1 := by
  by_contra hn
  obtain ⟨hnpos, hdvd⟩ := ha
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p = 1 :=
    Nat.factorization_eq_one_of_squarefree hs (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
  have hcount : sigma 0 n = 2 ^ n.primeFactors.card := by
    rw [sigma_zero_apply, Nat.card_divisors hnpos.ne']
    calc
      (∏ p ∈ n.primeFactors, (n.factorization p + 1)) = ∏ _p ∈ n.primeFactors, 2 := by
        exact Finset.prod_congr rfl fun p hp => by rw [hfac p hp]
      _ = _ := Finset.prod_const _
  have hsum : sigma 1 n =
      2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, ((p + 1) / 2) := by
    rw [sigma_one_apply, Nat.sum_divisors hnpos.ne']
    calc
      (∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1), p ^ j) =
          ∏ p ∈ n.primeFactors, (2 * ((p + 1) / 2)) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        rw [hfac p hp]
        simp [Finset.sum_range_succ, add_comm]
        have hm := Nat.odd_iff.mp (odd_of_mem_primeFactors ho hp)
        omega
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const]
  rw [hcount, hsum, mul_comm n] at hdvd
  have hcancel : (∏ p ∈ n.primeFactors, ((p + 1) / 2)) ∣ n :=
    (mul_dvd_mul_iff_left (pow_ne_zero _ (by decide))).mp hdvd
  have hmprime := Nat.minFac_prime hn
  have hmem : n.minFac ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hmprime, Nat.minFac_dvd n, hnpos.ne'⟩
  have hmdvd : (n.minFac + 1) / 2 ∣ n :=
    (Finset.dvd_prod_of_mem (fun p => (p + 1) / 2) hmem).trans hcancel
  have hmod := Nat.odd_iff.mp (odd_of_mem_primeFactors ho hmem)
  have htwo := hmprime.two_le
  have hle := Nat.minFac_le_of_dvd (by omega : 2 ≤ (n.minFac + 1) / 2) hmdvd
  omega

/-- The local divisibility obstruction for two distinct odd prime bases. -/
def H1 : Prop :=
  ∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → Odd p → Odd q →
    0 < a → 0 < b → (1 < a ∨ 1 < b) →
    ¬ ((∑ i ∈ Finset.range (a + 1), p ^ i) *
      (∑ j ∈ Finset.range (b + 1), q ^ j) ∣ p ^ a * q ^ b * ((a + 1) * (b + 1)))

/-- The reduced denominator obstruction for at least three distinct prime factors. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → ¬ Squarefree n → 3 ≤ n.primeFactors.card →
    1 < (sigma 1 n).gcd n → ¬ (sigma 1 n / (sigma 1 n).gcd n ∣ sigma 0 n)

theorem main : H1 → H2 → OMA.R_OeisA1599_eq_one_of_odd_of_a_R1.H2 := by
  intro htwo hmany n ha ho hpp
  by_contra hn
  have hns : ¬ Squarefree n := fun hs => hn (odd_squarefree_eq_one ha ho hs)
  obtain ⟨hnpos, hdvd⟩ := ha
  have hcard : 1 < n.primeFactors.card := Finset.one_lt_card_iff_nontrivial.mpr <|
    (Nat.not_isPrimePow_iff_nontrivial_of_two_le (by omega)).mp hpp
  by_cases hc : n.primeFactors.card = 2
  · obtain ⟨p, q, hpq, hfac⟩ := Finset.card_eq_two.mp hc
    have hp : p ∈ n.primeFactors := by simp [hfac]
    have hq : q ∈ n.primeFactors := by simp [hfac]
    have hpprime := Nat.prime_of_mem_primeFactors hp
    have hqprime := Nat.prime_of_mem_primeFactors hq
    let a := n.factorization p
    let b := n.factorization q
    have ha' : 0 < a := hpprime.factorization_pos_of_dvd hnpos.ne'
      (Nat.dvd_of_mem_primeFactors hp)
    have hb' : 0 < b := hqprime.factorization_pos_of_dvd hnpos.ne'
      (Nat.dvd_of_mem_primeFactors hq)
    have hrepeated : 1 < a ∨ 1 < b := by
      by_contra h
      apply hns
      apply (Nat.squarefree_iff_factorization_le_one hnpos.ne').mpr
      intro r
      by_cases hr : r ∈ n.primeFactors
      · rw [hfac, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl <;> omega
      · rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hr
        simp [hr]
    have heq : p ^ a * q ^ b = n := by
      simpa [Nat.support_factorization, hfac, hpq, a, b, Finsupp.prod] using
        Nat.prod_factorization_pow_eq_self hnpos.ne'
    have hcop : Nat.Coprime (p ^ a) (q ^ b) :=
      ((hpprime.coprime_iff_not_dvd.mpr fun h =>
        hpq ((Nat.prime_dvd_prime_iff_eq hpprime hqprime).mp h)).pow_left a).pow_right b
    rw [← heq, isMultiplicative_sigma.map_mul_of_coprime hcop,
      isMultiplicative_sigma.map_mul_of_coprime hcop,
      sigma_one_apply_prime_pow hpprime, sigma_one_apply_prime_pow hqprime,
      sigma_zero_apply_prime_pow hpprime, sigma_zero_apply_prime_pow hqprime] at hdvd
    exact htwo p q a b hpprime hqprime hpq (odd_of_mem_primeFactors ho hp)
      (odd_of_mem_primeFactors ho hq) ha' hb' hrepeated hdvd
  · have hdvd' : sigma 1 n ∣ (sigma 1 n).gcd n * sigma 0 n :=
      dvd_gcd_mul_of_dvd_mul hdvd
    have hlt : sigma 0 n < sigma 1 n := by
      have hcount : sigma 0 n = ∑ _d ∈ n.divisors, 1 := by simp [sigma_apply]
      rw [hcount, sigma_one_apply]
      exact Finset.sum_lt_sum (fun d hd => Nat.pos_of_mem_divisors hd)
        ⟨n, Nat.mem_divisors_self n hnpos.ne', by omega⟩
    have hgpos := Nat.gcd_pos_of_pos_right (sigma 1 n) hnpos
    have hg : 1 < (sigma 1 n).gcd n := by
      by_contra h
      have he : (sigma 1 n).gcd n = 1 := by omega
      rw [he, one_mul] at hdvd'
      exact (not_le_of_gt hlt) (Nat.le_of_dvd (sigma_pos 0 n hnpos.ne') hdvd')
    exact hmany n ho hns (by omega) hg
      ((Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left _ _) hgpos).mpr
        (by simpa [mul_comm] using hdvd'))

end OMA.R_OeisA1599_eq_one_of_odd_of_a_R1_H2_R2
