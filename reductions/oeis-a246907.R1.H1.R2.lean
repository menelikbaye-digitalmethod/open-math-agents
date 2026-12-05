import OMAReductions.R_oeis_a246907_R1
import Mathlib

/-! Odd solutions of A246907, parameterized by square roots and their three-adic divisor sums. -/

namespace SigmaThree

open Finset ArithmeticFunction

private theorem parity_local (p e : ℕ) (he : Odd e) :
    2 ∣ p^e * (∑ i ∈ range (e+1), p^i) := by
  obtain ⟨j, rfl⟩ := he
  by_cases hp : 2 ∣ p
  · exact dvd_mul_of_dvd_left (hp.trans (dvd_pow_self _ (by omega))) _
  · apply dvd_mul_of_dvd_right
    have ho : Odd p := Nat.not_even_iff_odd.mp (by simpa [even_iff_two_dvd] using hp)
    induction j with
    | zero => simpa [sum_range_succ, Nat.add_comm] using (show 2 ∣ p+1 by
                obtain ⟨k,h⟩ := ho; omega)
    | succ j ih =>
      rw [show 2*(j+1)+1+1 = (2*j+1+1)+1+1 by omega, sum_range_succ, sum_range_succ,
        add_assoc]
      apply dvd_add ih
      rw [pow_succ p (2*j+1+1), ← mul_one_add]
      exact dvd_mul_of_dvd_right (by obtain ⟨k,h⟩ := ho; omega) _

private theorem two_pow_odd_card_dvd_sigma_mul {k : ℕ} (hk : 0 < k) :
    2 ^ (k.primeFactors.filter (fun p => Odd (k.factorization p))).card ∣ k * sigma 1 k := by
  let E := k.primeFactors.filter (fun p => Odd (k.factorization p))
  let g (p : ℕ) := p^(k.factorization p) * ∑ i ∈ range (k.factorization p + 1), p^i
  have h1 : (∏ _p ∈ E, 2) ∣ ∏ p ∈ E, g p :=
    prod_dvd_prod_of_dvd _ _ fun p hp => parity_local _ _ (mem_filter.mp hp).2
  have h2 := h1.trans (prod_dvd_prod_of_subset E k.primeFactors g (filter_subset _ _))
  have hprod : (∏ p ∈ k.primeFactors, g p) = k * sigma 1 k := by
    simp only [g, prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hk.ne']
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hk.ne']
    simp
  simpa only [prod_const, hprod, E] using h2

private theorem isSquare_of_odd_sigma_mul {k : ℕ} (hk : 0 < k) (hodd : Odd (k * sigma 1 k)) :
    IsSquare k := by
  have hd := two_pow_odd_card_dvd_sigma_mul hk
  have hE : (k.primeFactors.filter (fun p => Odd (k.factorization p))).card = 0 := by
    by_contra h
    have even := (dvd_pow_self 2 h).trans hd
    obtain ⟨x,hx⟩ := hodd
    omega
  have hall (p : ℕ) (hp : p ∈ k.primeFactors) : Even (k.factorization p) := by
    by_contra hn
    have mem : p ∈ k.primeFactors.filter (fun q => Odd (k.factorization q)) := mem_filter.mpr ⟨hp, Nat.not_even_iff_odd.mp hn⟩
    rw [card_eq_zero.mp hE] at mem
    exact notMem_empty _ mem
  refine ⟨∏ p ∈ k.primeFactors, p^(k.factorization p / 2), ?_⟩
  rw [← prod_mul_distrib]
  calc
    k = ∏ p ∈ k.primeFactors, p^(k.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hk.ne'
    _ = _ := by
      apply prod_congr rfl
      intro p hp
      rw [← pow_add]
      congr 1
      obtain ⟨x,hx⟩ := hall p hp
      omega


private theorem sigma_lower_of_two_divisors {m a b : ℕ}
    (ha : a ∈ m.divisors) (hb : b ∈ m.divisors) (hab : a ≠ b) :
    a + b ≤ sigma 1 m := by
  rw [sigma_one_apply]
  calc
    a + b = ∑ d ∈ ({a, b} : Finset ℕ), d := by simp [hab]
    _ ≤ ∑ d ∈ m.divisors, d := by
      apply Finset.sum_le_sum_of_subset
      intro d hd
      simp only [mem_insert, mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact ha
      · exact hb

theorem odd_solution_square {n : ℕ} (hn : 2 ≤ n) (ho : Odd n)
    (heq : sigma 1 (n + sigma 1 n) = 3 * n) :
    ∃ s : ℕ, Odd s ∧ n + sigma 1 n = s^2 := by
  have hn0 : n ≠ 0 := by omega
  have hsig : n + 1 ≤ sigma 1 n :=
    sigma_lower_of_two_divisors
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩)
      (Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩) (by omega)
  let m := n + sigma 1 n
  change sigma 1 m = 3 * n at heq
  have hm : 2 * n < m := by dsimp [m]; omega
  have hm0 : m ≠ 0 := by omega
  have homo : Odd m := Nat.not_even_iff_odd.mp (by
    rintro ⟨k, hk⟩
    have hdk : k ∣ m := ⟨2, by omega⟩
    have hbound := sigma_lower_of_two_divisors
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hm0⟩)
      (Nat.mem_divisors.mpr ⟨hdk, hm0⟩) (show m ≠ k by omega)
    omega)
  have hodd : Odd (m * sigma 1 m) :=
    homo.mul (heq ▸ ((show Odd (3 : ℕ) by decide).mul ho))
  obtain ⟨s, hs⟩ := isSquare_of_odd_sigma_mul (Nat.pos_of_ne_zero hm0) hodd
  refine ⟨s, ?_, by simpa [pow_two] using hs⟩
  rw [hs] at homo
  exact (Nat.odd_mul.mp homo).1

end SigmaThree


namespace SigmaThree

open ArithmeticFunction Finset

theorem prime_power_not_square_of_mod_four_eq_three (p e s : ℕ)
    (hp : p.Prime) (hp4 : p % 4 = 3) :
    p^e + sigma 1 (p^e) ≠ s^2 := by
  intro hs
  let b := 2 * p - 1
  have hb8 : b % 8 = 5 := by dsimp [b]; omega
  have hbOdd : Odd b := Nat.odd_iff.mpr (by dsimp [b]; omega)
  have hJ : jacobiSym 2 b = -1 := by
    rw [jacobiSym.at_two hbOdd, ZMod.χ₈_nat_mod_eight, hb8]
    decide
  have hb₀ : 2 * (p : ZMod b) - 1 = 0 := by
    have h : 2 * p = b + 1 := by dsimp [b]; omega
    have hcast := congrArg (fun n : ℕ => (n : ZMod b)) h
    push_cast at hcast
    rw [hcast]
    simp
  rw [sigma_one_apply_prime_pow hp] at hs
  have hs' := congrArg (fun n : ℕ => (n : ZMod b)) hs
  push_cast at hs'
  have hm : ((p : ZMod b) - 1) * (s : ZMod b)^2 = -1 := by
    rw [← hs', mul_add, mul_geom_sum, pow_succ]
    linear_combination ((p : ZMod b)^e) * hb₀
  have hsq : (s : ZMod b)^2 = 2 := by
    linear_combination -2 * hm + (s : ZMod b)^2 * hb₀
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one hJ
  exact ⟨(s : ZMod b), by simpa [pow_two] using hsq.symm⟩

end SigmaThree


namespace OMA.R_oeis_a246907_R1_H1_R2

open Finset ArithmeticFunction

/-- The exact power of three contributed by the prime powers of an odd-square root. -/
def H1 : Prop := ∀ s : ℕ, s ≠ 0 →
  (sigma 1 (s^2)).factorization 3 =
    ∑ p ∈ s.primeFactors, if p % 3 = 1 then (2*s.factorization p+1).factorization 3 else 0

/-- Direct divisor-sum check at small roots. -/
def H2 : Prop := ∀ s : ℕ, s ≤ 1000 → Odd s → 3 ∣ sigma 1 (s^2) →
  2 ≤ sigma 1 (s^2) / 3 →
  let n := sigma 1 (s^2) / 3
  n + sigma 1 n ≠ s^2

/-- Remaining equation after stripping the full power of three. The geometric
sum is the divisor sum of the three-part of the reconstructed candidate. -/
def H3 : Prop := ∀ s : ℕ, 1000 < s → Odd s →
  let a := ∑ p ∈ s.primeFactors, if p % 3 = 1 then (2*s.factorization p+1).factorization 3 else 0
  let t := sigma 1 (s^2)
  let u := t / 3^a
  0 < a → 2*t < 3*s^2 →
  (∀ p e : ℕ, p.Prime → p % 4 = 3 → 3^(a-1)*u ≠ p^e) →
  3^(a-1)*u + (∑ i ∈ range a, 3^i) * sigma 1 u ≠ s^2

theorem main : H1 → H2 → H3 → OMA.R_oeis_a246907_R1.H1 := by
  intro localVal small large n hn ho heq
  obtain ⟨s, hs, hsq⟩ := SigmaThree.odd_solution_square hn ho heq
  have ht : sigma 1 (s^2) = 3*n := hsq ▸ heq
  have hn0 : n ≠ 0 := by omega
  have ht0 : sigma 1 (s^2) ≠ 0 := by omega
  by_cases hsmall : s ≤ 1000
  · have hdiv : 3 ∣ sigma 1 (s^2) := ⟨n, ht⟩
    have hquot : sigma 1 (s^2) / 3 = n := by omega
    exact small s hsmall hs hdiv (by omega) (hquot ▸ hsq)
  let a := ∑ p ∈ s.primeFactors, if p % 3 = 1 then (2*s.factorization p+1).factorization 3 else 0
  let u := sigma 1 (s^2) / 3^a
  have ha : (sigma 1 (s^2)).factorization 3 = a := localVal s (by omega)
  have ha' : a = n.factorization 3 + 1 := by
    rw [← ha, ht, Nat.factorization_mul (by decide) hn0, Finsupp.add_apply]
    simp [Nat.Prime.factorization_self (by decide : Nat.Prime 3), Nat.add_comm]
  have hr : 3^a * u = sigma 1 (s^2) := by
    dsimp only [u]; rw [← ha]
    exact Nat.ordProj_mul_ordCompl_eq_self _ 3
  have hrec : 3^(a-1)*u = n := by
    rw [ha', pow_succ] at hr
    rw [ha', Nat.add_sub_cancel]
    nlinarith only [ht, hr]
  have hcu : Nat.Coprime (3^(a-1)) u := by
    apply Nat.Coprime.pow_left
    dsimp only [u]; rw [← ha]
    exact Nat.coprime_ordCompl (by decide) ht0
  have hstrict : n + 1 ≤ sigma 1 n :=
    SigmaThree.sigma_lower_of_two_divisors
      (Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩)
      (Nat.mem_divisors.mpr ⟨one_dvd _, hn0⟩) (by omega)
  have hprime (p e : ℕ) (hp : p.Prime) (hp4 : p % 4 = 3) : 3^(a-1)*u ≠ p^e := by
    rw [hrec]
    intro h
    exact SigmaThree.prime_power_not_square_of_mod_four_eq_three p e s hp hp4 (h ▸ hsq)
  have hne := large s (by omega) hs (by change 0 < a; omega)
    (by omega) hprime
  apply hne
  change 3^(a-1)*u + (∑ i ∈ range a, 3^i) * sigma 1 u = s^2
  nth_rw 2 [← hrec] at hsq
  rw [isMultiplicative_sigma.map_mul_of_coprime hcu, sigma_one_apply_prime_pow (by decide : Nat.Prime 3)] at hsq
  rw [hrec, show a-1+1 = a by omega] at *
  exact hsq

end OMA.R_oeis_a246907_R1_H1_R2