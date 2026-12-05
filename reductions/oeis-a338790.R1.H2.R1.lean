import OMAReductions.R_oeis_a338790_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic

-- Credit: @jjbaloo2023
-- Formalizes the fourth-power-free subcase of Theorem 3, Broughan, De Koninck,
-- Katai and Luca, Journal of Integer Sequences 15 (2012), Article 12.7.5.
-- https://cs.uwaterloo.ca/journals/JIS/VOL15/Broughan/broughan20.pdf
-- The remaining hypothesis permits a prime fourth-power divisor.

namespace OMA.R_oeis_a338790_R1_H2_R1

open OMA.S_oeis_a338790 (rad)

open Finset ArithmeticFunction

lemma sigma_product {n : ℕ} (hn : n ≠ 0) :
    sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) :=
  IsMultiplicative.multiplicative_factorization (sigma 1) isMultiplicative_sigma hn

lemma component_divides {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n) :
    sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
  rw [sigma_product hn]
  exact Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hd, hn⟩)

lemma two_components {n p q : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ n) (hdq : q ∣ n) (hne : p ≠ q) :
    sigma 1 (p ^ n.factorization p) * sigma 1 (q ^ n.factorization q) ∣ sigma 1 n := by
  classical
  rw [sigma_product hn]
  have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdp, hn⟩
    · have heq : x = q := Finset.mem_singleton.mp hx
      subst x
      exact Nat.mem_primeFactors.mpr ⟨hq, hdq, hn⟩
  simpa [Finset.prod_pair hne] using
    Finset.prod_dvd_prod_of_subset {p, q} n.primeFactors
      (fun t => sigma 1 (t ^ n.factorization t)) hsub

lemma three_components {n p q t : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hdp : p ∣ n) (hdq : q ∣ n) (hdt : t ∣ n)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t) :
    sigma 1 (p ^ n.factorization p) * sigma 1 (q ^ n.factorization q) *
      sigma 1 (t ^ n.factorization t) ∣ sigma 1 n := by
  classical
  rw [sigma_product hn]
  have hsub : ({p, q, t} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨hp, hdp, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨hq, hdq, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨ht, hdt, hn⟩
  simpa [hpq, hpt, hqt, mul_assoc] using
    Finset.prod_dvd_prod_of_subset {p, q, t} n.primeFactors
      (fun a => sigma 1 (a ^ n.factorization a)) hsub

lemma no_prime_cube {r l : ℕ} (hr : Squarefree r) (hl : l.Prime) : ¬ l ^ 3 ∣ r ^ 2 := by
  intro hd
  have hsmall := hr.natFactorization_le_one l
  have hlarge := (hl.pow_dvd_iff_le_factorization (pow_ne_zero 2 hr.ne_zero)).mp hd
  simp only [Nat.factorization_pow, Finsupp.nsmul_apply, nsmul_eq_mul] at hlarge
  omega

lemma exponent_cases {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hfree : ∀ l : ℕ, l.Prime → ¬ l ^ 4 ∣ n) :
    n.factorization p = 1 ∨ n.factorization p = 2 ∨ n.factorization p = 3 := by
  have hlo := hp.factorization_pos_of_dvd hn hd
  have hhi : n.factorization p < 4 := by
    by_contra h
    exact hfree p hp ((hp.pow_dvd_iff_le_factorization hn).mpr (by omega))
  omega

lemma successor_divides {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) (hd : p ∣ n)
    (hfree : ∀ l : ℕ, l.Prime → ¬ l ^ 4 ∣ n) (hnot : n.factorization p ≠ 2) :
    p + 1 ∣ sigma 1 (p ^ n.factorization p) := by
  rcases exponent_cases hn hp hd hfree with he | he | he
  · rw [he, sigma_one_apply_prime_pow hp]
    simpa [Finset.sum_range_succ, add_comm] using (dvd_refl (p + 1))
  · exact (hnot he).elim
  · rw [he, sigma_one_apply_prime_pow hp]
    refine ⟨p ^ 2 + 1, ?_⟩
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero]
    ring

lemma prime_from_component {n r p q : ℕ} (hn : n ≠ 0) (hrd : r ∣ n)
    (heq : sigma 1 n = r ^ 2) (hp : p.Prime) (hdp : p ∣ n) (hq : q.Prime)
    (hqcomp : q ∣ sigma 1 (p ^ n.factorization p)) : q ∣ n := by
  have hqpow : q ∣ r ^ 2 := by rw [← heq]; exact hqcomp.trans (component_divides hn hp hdp)
  exact (hq.dvd_of_dvd_pow hqpow).trans hrd

lemma successor_forward {n r p q : ℕ} (hn : n ≠ 0) (hrd : r ∣ n)
    (heq : sigma 1 n = r ^ 2) (hp : p.Prime) (hdp : p ∣ n) (hq : q.Prime)
    (hfree : ∀ l : ℕ, l.Prime → ¬ l ^ 4 ∣ n) (hnot : n.factorization p ≠ 2)
    (hqd : q ∣ p + 1) : q ∣ n :=
  prime_from_component hn hrd heq hp hdp hq
    (hqd.trans (successor_divides hn hp hdp hfree hnot))

lemma square_forward {n r p q : ℕ} (hn : n ≠ 0) (hrd : r ∣ n)
    (heq : sigma 1 n = r ^ 2) (hp : p.Prime) (hdp : p ∣ n) (hq : q.Prime)
    (hsq : n.factorization p = 2) (hqd : q ∣ p ^ 2 + p + 1) : q ∣ n := by
  apply prime_from_component hn hrd heq hp hdp hq
  rw [hsq, sigma_one_apply_prime_pow hp]
  simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using hqd

lemma square_of_eight {n r p : ℕ} (hn : n ≠ 0) (hr : Squarefree r)
    (heq : sigma 1 n = r ^ 2) (hp : p.Prime) (hd : p ∣ n)
    (hfree : ∀ l : ℕ, l.Prime → ¬ l ^ 4 ∣ n) (h8 : 8 ∣ p + 1) :
    n.factorization p = 2 := by
  by_contra hnot
  have hbad := (h8.trans (successor_divides hn hp hd hfree hnot)).trans (component_divides hn hp hd)
  rw [heq] at hbad
  exact no_prime_cube hr Nat.prime_two hbad

lemma square_of_product {n r p q d e : ℕ} (hn : n ≠ 0) (hr : Squarefree r)
    (heq : sigma 1 n = r ^ 2) (hp : p.Prime) (hq : q.Prime)
    (hdp : p ∣ n) (hdq : q ∣ n) (hne : p ≠ q)
    (hfree : ∀ l : ℕ, l.Prime → ¬ l ^ 4 ∣ n)
    (hd : d ∣ p + 1) (he : e ∣ sigma 1 (q ^ n.factorization q)) (h8 : 8 ∣ d * e) :
    n.factorization p = 2 := by
  by_contra hnot
  have hdp' := hd.trans (successor_divides hn hp hdp hfree hnot)
  have hbad := (h8.trans (mul_dvd_mul hdp' he)).trans (two_components hn hp hq hdp hdq hne)
  rw [heq] at hbad
  exact no_prime_cube hr Nat.prime_two hbad

lemma square_three_divides {n p : ℕ} (hp : p.Prime) (hsq : n.factorization p = 2)
    (h3 : 3 ∣ p ^ 2 + p + 1) : 3 ∣ sigma 1 (p ^ n.factorization p) := by
  rw [hsq, sigma_one_apply_prime_pow hp]
  simpa [Finset.sum_range_succ, add_comm, add_left_comm, add_assoc] using h3

lemma triple_square_false {n r p q t : ℕ} (hn : n ≠ 0) (hr : Squarefree r)
    (heq : sigma 1 n = r ^ 2) (hp : p.Prime) (hq : q.Prime) (ht : t.Prime)
    (hdp : p ∣ n) (hdq : q ∣ n) (hdt : t ∣ n)
    (hpq : p ≠ q) (hpt : p ≠ t) (hqt : q ≠ t)
    (hep : n.factorization p = 2) (heq' : n.factorization q = 2) (het : n.factorization t = 2)
    (h3p : 3 ∣ p ^ 2 + p + 1) (h3q : 3 ∣ q ^ 2 + q + 1) (h3t : 3 ∣ t ^ 2 + t + 1) : False := by
  have hprod := mul_dvd_mul (mul_dvd_mul (square_three_divides hp hep h3p)
    (square_three_divides hq heq' h3q)) (square_three_divides ht het h3t)
  have hbad := hprod.trans (three_components hn hp hq ht hdp hdq hdt hpq hpt hqt)
  rw [heq] at hbad
  exact no_prime_cube hr Nat.prime_three hbad

set_option maxRecDepth 4096 in
lemma fourthfree_contradiction {n r : ℕ} (hn : 0 < n) (hr : Squarefree r) (hrd : r ∣ n)
    (heq : sigma 1 n = r ^ 2) (h4 : 4 ∣ n)
    (hfree : ∀ l : ℕ, l.Prime → ¬ l ^ 4 ∣ n) : False := by
  have hn0 : n ≠ 0 := by omega
  have fs {p q : ℕ} (hp : p.Prime) (hdp : p ∣ n) (hsq : n.factorization p = 2)
      (hq : q.Prime) (hqd : q ∣ p ^ 2 + p + 1) : q ∣ n :=
    square_forward hn0 hrd heq hp hdp hq hsq hqd
  have fo {p q : ℕ} (hp : p.Prime) (hdp : p ∣ n) (hnot : n.factorization p ≠ 2)
      (hq : q.Prime) (hqd : q ∣ p + 1) : q ∣ n :=
    successor_forward hn0 hrd heq hp hdp hq hfree hnot hqd
  have mc {p d : ℕ} (hp : p.Prime) (hdp : p ∣ n) (hnot : n.factorization p ≠ 2)
      (hd : d ∣ p + 1) : d ∣ sigma 1 (p ^ n.factorization p) :=
    hd.trans (successor_divides hn0 hp hdp hfree hnot)
  have f8 {p : ℕ} (hp : p.Prime) (hdp : p ∣ n) (h8 : 8 ∣ p + 1) :
      n.factorization p = 2 := square_of_eight hn0 hr heq hp hdp hfree h8
  have fp {p q d e : ℕ} (hp : p.Prime) (hq : q.Prime) (hdp : p ∣ n) (hdq : q ∣ n)
      (hne : p ≠ q) (hd : d ∣ p + 1) (he : e ∣ sigma 1 (q ^ n.factorization q))
      (h8 : 8 ∣ d * e) : n.factorization p = 2 :=
    square_of_product hn0 hr heq hp hq hdp hdq hne hfree hd he h8
  have h2 : 2 ∣ n := (by norm_num : 2 ∣ 4).trans h4
  have h4' : 2 ^ 2 ∣ n := by simpa using h4
  have h2low := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h4'
  have h2cases : n.factorization 2 = 2 ∨ n.factorization 2 = 3 := by
    have h := exponent_cases hn0 Nat.prime_two h2 hfree
    omega
  rcases h2cases with e2 | e2
  · have h7 : 7 ∣ n := fs Nat.prime_two h2 e2 (by norm_num) (by norm_num)
    have e7 : n.factorization 7 = 2 := f8 (by norm_num) h7 (by norm_num)
    have h19 : 19 ∣ n := fs (by norm_num) h7 e7 (by norm_num) (by norm_num)
    by_cases e19 : n.factorization 19 = 2
    · have h127 : 127 ∣ n := fs (by norm_num) h19 e19 (by norm_num) (by norm_num)
      have e127 : n.factorization 127 = 2 := f8 (by norm_num) h127 (by norm_num)
      apply triple_square_false (p := 7) (q := 19) (t := 127) hn0 hr heq <;>
        first | assumption | norm_num
    · have h19four : 4 ∣ sigma 1 (19 ^ n.factorization 19) :=
        mc (by norm_num) h19 e19 (by norm_num)
      have h5 : 5 ∣ n := fo (by norm_num) h19 e19 (by norm_num) (by norm_num)
      have e5 : n.factorization 5 = 2 := fp (by norm_num) (by norm_num) h5 h19
        (by norm_num) (by norm_num : 2 ∣ 5 + 1) h19four (by norm_num)
      have h31 : 31 ∣ n := fs (by norm_num) h5 e5 (by norm_num) (by norm_num)
      have e31 : n.factorization 31 = 2 := f8 (by norm_num) h31 (by norm_num)
      have h331 : 331 ∣ n := fs (by norm_num) h31 e31 (by norm_num) (by norm_num)
      have e331 : n.factorization 331 = 2 := fp (by norm_num) (by norm_num) h331 h19
        (by norm_num) (by norm_num : 2 ∣ 331 + 1) h19four (by norm_num)
      apply triple_square_false (p := 7) (q := 31) (t := 331) hn0 hr heq <;>
        first | assumption | norm_num
  · have h3 : 3 ∣ n := by
      apply prime_from_component hn0 hrd heq Nat.prime_two h2 Nat.prime_three
      rw [e2, sigma_one_apply_prime_pow Nat.prime_two]
      norm_num [Finset.sum_range_succ]
    have h5 : 5 ∣ n := by
      apply prime_from_component hn0 hrd heq Nat.prime_two h2 (by norm_num)
      rw [e2, sigma_one_apply_prime_pow Nat.prime_two]
      norm_num [Finset.sum_range_succ]
    by_cases e3 : n.factorization 3 = 2
    · have h13 : 13 ∣ n := fs Nat.prime_three h3 e3 (by norm_num) (by norm_num)
      by_cases e13 : n.factorization 13 = 2
      · have h61 : 61 ∣ n := fs (by norm_num) h13 e13 (by norm_num) (by norm_num)
        by_cases e61 : n.factorization 61 = 2
        · have h97 : 97 ∣ n := fs (by norm_num) h61 e61 (by norm_num) (by norm_num)
          by_cases e97 : n.factorization 97 = 2
          · apply triple_square_false (p := 13) (q := 61) (t := 97) hn0 hr heq <;>
              first | assumption | norm_num
          · have h97even : 2 ∣ sigma 1 (97 ^ n.factorization 97) :=
              mc (by norm_num) h97 e97 (by norm_num)
            have h7 : 7 ∣ n := fo (by norm_num) h97 e97 (by norm_num) (by norm_num)
            have e7 : n.factorization 7 = 2 := f8 (by norm_num) h7 (by norm_num)
            have h19 : 19 ∣ n := fs (by norm_num) h7 e7 (by norm_num) (by norm_num)
            have e19 : n.factorization 19 = 2 := fp (by norm_num) (by norm_num) h19 h97
              (by norm_num) (by norm_num : 4 ∣ 19 + 1) h97even (by norm_num)
            have h127 : 127 ∣ n := fs (by norm_num) h19 e19 (by norm_num) (by norm_num)
            have e127 : n.factorization 127 = 2 := f8 (by norm_num) h127 (by norm_num)
            apply triple_square_false (p := 7) (q := 19) (t := 127) hn0 hr heq <;>
              first | assumption | norm_num
        · have h61even : 2 ∣ sigma 1 (61 ^ n.factorization 61) :=
            mc (by norm_num) h61 e61 (by norm_num)
          have h31 : 31 ∣ n := fo (by norm_num) h61 e61 (by norm_num) (by norm_num)
          have e31 : n.factorization 31 = 2 := f8 (by norm_num) h31 (by norm_num)
          have h331 : 331 ∣ n := fs (by norm_num) h31 e31 (by norm_num) (by norm_num)
          have e331 : n.factorization 331 = 2 := fp (by norm_num) (by norm_num) h331 h61
            (by norm_num) (by norm_num : 4 ∣ 331 + 1) h61even (by norm_num)
          apply triple_square_false (p := 13) (q := 31) (t := 331) hn0 hr heq <;>
            first | assumption | norm_num
      · have h13even : 2 ∣ sigma 1 (13 ^ n.factorization 13) :=
          mc (by norm_num) h13 e13 (by norm_num)
        have h7 : 7 ∣ n := fo (by norm_num) h13 e13 (by norm_num) (by norm_num)
        have e7 : n.factorization 7 = 2 := f8 (by norm_num) h7 (by norm_num)
        have h19 : 19 ∣ n := fs (by norm_num) h7 e7 (by norm_num) (by norm_num)
        have e19 : n.factorization 19 = 2 := fp (by norm_num) (by norm_num) h19 h13
          (by norm_num) (by norm_num : 4 ∣ 19 + 1) h13even (by norm_num)
        have h127 : 127 ∣ n := fs (by norm_num) h19 e19 (by norm_num) (by norm_num)
        have e127 : n.factorization 127 = 2 := f8 (by norm_num) h127 (by norm_num)
        apply triple_square_false (p := 7) (q := 19) (t := 127) hn0 hr heq <;>
          first | assumption | norm_num
    · have h3four : 4 ∣ sigma 1 (3 ^ n.factorization 3) := mc Nat.prime_three h3 e3 (by norm_num)
      have e5 : n.factorization 5 = 2 := fp (by norm_num) Nat.prime_three h5 h3
        (by norm_num) (by norm_num : 2 ∣ 5 + 1) h3four (by norm_num)
      have h31 : 31 ∣ n := fs (by norm_num) h5 e5 (by norm_num) (by norm_num)
      have e31 : n.factorization 31 = 2 := f8 (by norm_num) h31 (by norm_num)
      have h331 : 331 ∣ n := fs (by norm_num) h31 e31 (by norm_num) (by norm_num)
      have e331 : n.factorization 331 = 2 := fp (by norm_num) Nat.prime_three h331 h3
        (by norm_num) (by norm_num : 2 ∣ 331 + 1) h3four (by norm_num)
      have h7 : 7 ∣ n := fs (by norm_num) h331 e331 (by norm_num) (by norm_num)
      have e7 : n.factorization 7 = 2 := f8 (by norm_num) h7 (by norm_num)
      apply triple_square_false (p := 7) (q := 31) (t := 331) hn0 hr heq <;>
        first | assumption | norm_num

lemma squarefree_prime_product (n : ℕ) : Squarefree (∏ p ∈ n.primeFactors, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqq := Nat.prime_of_mem_primeFactors hq
    apply Nat.coprime_iff_isRelPrime.mp
    exact hpp.coprime_iff_not_dvd.mpr (fun hd => hpq ((hqq.dvd_iff_eq hpp.ne_one).mp hd).symm)
  · intro p hp
    exact (Nat.prime_of_mem_primeFactors hp).squarefree

theorem fourthfree_case {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (hfree : ∀ p : ℕ, p.Prime → ¬ p ^ 4 ∣ n) :
    (∏ p ∈ n.primeFactors, p) ^ 2 ≠ sigma 1 n := by
  intro heq
  exact fourthfree_contradiction hn (squarefree_prime_product n) (Nat.prod_primeFactors_dvd n)
    heq.symm h4 hfree

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    (∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n) →
    rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    (∀ q : ℕ, q.Prime → ¬ q ^ 4 ∣ n) →
    rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1.H2 := by
  intro h1 h2 n hn h4 hmixed
  by_cases h : ∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n
  · exact h1 n hn h4 hmixed h
  · push_neg at h
    exact h2 n hn h4 hmixed h

theorem proved_H2 : H2 := by
  intro n hn h4 _ hfree
  simpa only [rad] using fourthfree_case hn h4 hfree

end OMA.R_oeis_a338790_R1_H2_R1
