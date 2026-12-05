import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1
import Mathlib

/-!
# Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H2.R1.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace Scratch1052R3H2

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = 2 * (2 ^ a * c) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ 2 * (2 ^ a * c) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h; omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h; omega
  have hp2ac : ¬ p ∣ 2 ^ a * c := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2a h1
    · exact hpc h2
  have hp2b : ¬ p ∣ 2 * (2 ^ a * c) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2 h1
    · exact hp2ac h2
  have hSprod : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.mp hlhs).resolve_left hp2b
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hSprod
  have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
  rwa [hEq]

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma two_adic_budget {c a : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ q ∈ S, (1 + q)) = 2 * (2 ^ a * c) * (∏ q ∈ S, q)) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
  let b := 2 ^ a * c
  let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hQodd : Odd (∏ q ∈ S, q) := prod_odd_of_forall_odd fun q hq =>
    (hS q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
  have hodd_rhs : Odd (c * ∏ q ∈ S, q) := hc.mul hQodd
  have hnot2 : ¬ 2 ∣ c * ∏ q ∈ S, q := fun h => by
    rcases hodd_rhs with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
  have hrhs_eq : 2 * (2 ^ a * c) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  have hfac_eq : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (2 ^ (a + 1) * (c * ∏ q ∈ S, q)).factorization 2 := by
    rw [hbal, hrhs_eq]
  rw [Nat.factorization_mul hu0 hP0, Finsupp.add_apply] at hfac_eq
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hQ0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero] at hfac_eq
  have hprod_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
    rw [Nat.factorization_prod (g := fun q => 1 + q) (fun q _ => by omega), Finsupp.finsetSum_apply]
  rw [← hprod_fac]
  omega

theorem r1_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          p ∈ S ∧ r ∈ S ∧ 2 * (p * r) ∣ 1 + q ∧ (∑ s ∈ S, (1 + s).factorization 2) ≤ a + 1 := by
  intro c hc _ a S b u _ hsub hS hbal q hq p r hp hr hdiv hgt
  have hpS : p ∈ S := prime_dvd_support_of_gt hc hq hp (lt_of_lt_of_le hgt (min_le_left p r)) hS hbal
    (dvd_trans (dvd_mul_right p r) hdiv)
  have hrS : r ∈ S := prime_dvd_support_of_gt hc hq hr (lt_of_lt_of_le hgt (min_le_right p r)) hS hbal
    (dvd_trans (dvd_mul_left r p) hdiv)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have hqodd : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by rcases hqodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h; omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h; omega
  have h2pr : 2 * (p * r) ∣ 1 + q := (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv
  exact ⟨hpS, hrS, h2pr, two_adic_budget hc hsub hS hbal⟩

end Scratch1052R3H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R1.H2 := Scratch1052R3H2.r1_h2
