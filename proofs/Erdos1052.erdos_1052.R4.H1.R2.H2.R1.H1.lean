import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1
import Mathlib

-- Credit: @ptc-prover-bot. The statement is word for word that of Erdos1052.erdos_1052.R3.H2.R1.H1; this is the
-- merged proof of that step (proofs/Erdos1052.erdos_1052.R3.H2.R1.H1.lean on main, Subbarao-Warren case analysis)
-- moved onto this reduction's H1, helper namespace renamed.

namespace E14UPC

theorem upc1052_sum_all (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem upc1052_prod_ne_zero (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem upc1052_sub_mem (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (upc1052_prod_ne_zero n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem upc1052_fact_ne (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem upc1052_pf_prod (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, upc1052_prod_ne_zero n T hT⟩
    exact dvd_trans (dvd_pow_self p (upc1052_fact_ne n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem upc1052_right_inv (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem upc1052_sum_eq_prod (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upc1052_sub_mem n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact upc1052_pf_prod n T hT
  · intro d hd
    exact upc1052_right_inv n hn d hd
  · intro T _
    rfl

theorem upc1052_formula (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← upc1052_sum_eq_prod n h.2, upc1052_sum_all n h.2, h.1]
  ring

theorem upc1052_three (a b c : ℕ) (ha : 2 ≤ a) (hab : a < b) (hbc : b < c)
    (hcab : Nat.Coprime a b) (hcac : Nat.Coprime a c) (hcbc : Nat.Coprime b c)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have ha3 : a ≤ 3 := by
    by_contra hh
    rw [not_le] at hh
    nlinarith [
      Nat.mul_le_mul_right c hab.le, Nat.mul_le_mul_left a hbc.le, Nat.mul_le_mul_right c hh,
      Nat.mul_le_mul_right (b*c) hh]
  interval_cases a
  · have hb6 : b ≤ 6 := by
      by_contra hh
      rw [not_le] at hh
      nlinarith [Nat.mul_le_mul_right c hh, Nat.mul_le_mul_left b hbc.le]
    interval_cases b
    · omega
    · have : c = 15 := by omega
      subst this; norm_num at hcab
    · have : c = 9 := by omega
      subst this; norm_num
    · norm_num at hcab
  · have hb4 : b ≤ 4 := by
      by_contra hh
      rw [not_le] at hh
      nlinarith [Nat.mul_le_mul_right c hh, Nat.mul_le_mul_left b hbc.le]
    interval_cases b
    have : c = 5 := by omega
    subst this; norm_num

theorem upc1052_two (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : (1 + a) * (1 + b) = 2 * (a * b)) : a * b = 6 := by
  rcases Nat.lt_or_ge a 3 with h3 | h3
  · have : a = 2 := by omega
    subst this; omega
  rcases Nat.lt_or_ge b 3 with h4 | h4
  · have : b = 2 := by omega
    subst this; omega
  nlinarith [Nat.mul_le_mul h3 h4]

theorem upc1052_three_any (a b c : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hcab : Nat.Coprime a b) (hcac : Nat.Coprime a c) (hcbc : Nat.Coprime b c)
    (h : (1 + a) * (1 + b) * (1 + c) = 2 * (a * b * c)) :
    a * b * c = 60 ∨ a * b * c = 90 := by
  have hab : a ≠ b := by
    rintro rfl; rw [Nat.coprime_self] at hcab; omega
  have hac : a ≠ c := by
    rintro rfl; rw [Nat.coprime_self] at hcac; omega
  have hbc : b ≠ c := by
    rintro rfl; rw [Nat.coprime_self] at hcbc; omega
  rcases Nat.lt_or_gt_of_ne hab with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hac with h2 | h2 <;>
    rcases Nat.lt_or_gt_of_ne hbc with h3 | h3
  · exact upc1052_three a b c ha h1 h3 hcab hcac hcbc h
  · have := upc1052_three a c b ha h2 h3 hcac hcab hcbc.symm (by linarith [h])
    rw [show a * b * c = a * c * b by ring]; exact this
  · omega
  · have := upc1052_three c a b hc h2 h1 hcac.symm hcbc.symm hcab (by linarith [h])
    rw [show a * b * c = c * a * b by ring]; exact this
  · have := upc1052_three b a c hb h1 h2 hcab.symm hcbc hcac (by linarith [h])
    rw [show a * b * c = b * a * c by ring]; exact this
  · omega
  · have := upc1052_three b c a hb h3 h2 hcbc hcab.symm hcac.symm (by linarith [h])
    rw [show a * b * c = b * c * a by ring]; exact this
  · have := upc1052_three c b a hc h3 h1 hcbc.symm hcac.symm hcab.symm (by linarith [h])
    rw [show a * b * c = c * b * a by ring]; exact this

theorem upc1052_part_ge (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (upc1052_fact_ne n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem upc1052_part_cop (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

theorem upc1052_main : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H1 := by
  intro n hn hcard
  have hf := upc1052_formula n hn
  have hnp := Nat.prod_primeFactors_pow_factorization hn.2.ne'
  have hpos := hn.2
  interval_cases hk : n.primeFactors.card
  · rw [Finset.card_eq_zero] at hk
    rw [hk, Finset.prod_empty] at hf
    omega
  · obtain ⟨p, hP⟩ := Finset.card_eq_one.1 hk
    have hpP : p ∈ n.primeFactors := by rw [hP]; simp
    have h2 := upc1052_part_ge n p hpP
    rw [hP, Finset.prod_singleton] at hf
    rw [hP, Finset.prod_singleton] at hnp
    omega
  · obtain ⟨p, q, hpq, hP⟩ := Finset.card_eq_two.1 hk
    have hpP : p ∈ n.primeFactors := by rw [hP]; simp
    have hqP : q ∈ n.primeFactors := by rw [hP]; simp
    have h2 := upc1052_two _ _ (upc1052_part_ge n p hpP) (upc1052_part_ge n q hqP)
    rw [hP, Finset.prod_pair hpq] at hf hnp
    left
    rw [hnp]
    exact h2 (by rw [hf, ← hnp])
  · obtain ⟨p, q, r, hpq, hpr, hqr, hP⟩ := Finset.card_eq_three.1 hk
    have hpP : p ∈ n.primeFactors := by rw [hP]; simp
    have hqP : q ∈ n.primeFactors := by rw [hP]; simp
    have hrP : r ∈ n.primeFactors := by rw [hP]; simp
    have h3 := upc1052_three_any _ _ _ (upc1052_part_ge n p hpP) (upc1052_part_ge n q hqP)
      (upc1052_part_ge n r hrP) (upc1052_part_cop n p q hpP hqP hpq)
      (upc1052_part_cop n p r hpP hrP hpr) (upc1052_part_cop n q r hqP hrP hqr)
    have hnot : p ∉ ({q, r} : Finset ℕ) := by simp [hpq, hpr]
    rw [hP, Finset.prod_insert hnot, Finset.prod_pair hqr] at hf hnp
    right
    rw [hnp, ← mul_assoc]
    rw [← mul_assoc] at hnp
    rcases h3 (by rw [← mul_assoc] at hf; rw [hf, ← hnp]) with h | h
    · left; exact h
    · right; exact h

end E14UPC

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R2_H2_R1.H1 := E14UPC.upc1052_main

