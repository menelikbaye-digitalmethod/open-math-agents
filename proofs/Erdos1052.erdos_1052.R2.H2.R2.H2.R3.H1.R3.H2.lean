import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3
import Mathlib

/-!
# Erdos1052.erdos_1052.R2.H2.R2.H2.R3.H1.R3.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace Scratch1052R3H1

open scoped BigOperators ArithmeticFunction.Omega
open ArithmeticFunction

theorem r3_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ q ∈ S, (1 + q)) = 2 * b * (∏ q ∈ S, q) →
        ∀ t ∈ S, c + 1 < t → t ∣ 2 ^ a + 1 ∨ ∃ y ∈ S, t ∣ 1 + y := by
  intro c hc _ a S b u _ _ hS hbal t ht htc
  have htP : t.Prime := (hS t ht).1
  have hdvd_rhs : t ∣ 2 * b * (∏ q ∈ S, q) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ ht) _
  rw [← hbal] at hdvd_rhs
  rcases htP.dvd_mul.mp hdvd_rhs with htu | htprod
  · obtain ⟨p, hp, htp⟩ := (htP.prime.dvd_finsetProd_iff _).mp htu
    have h2a0 : 2 ^ a ≠ 0 := by positivity
    have hc0 : c ≠ 0 := hc.pos.ne'
    by_cases hp2 : p = 2
    · left
      subst hp2
      have hcop : Nat.Coprime (2 ^ a) c := (Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
        rcases hc with ⟨k, rfl⟩; rcases h with ⟨m, hm⟩; omega).pow_left a
      have hfac2 : (2 ^ a * c).factorization 2 = a := by
        rw [Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (fun h => by
            rcases hc with ⟨k, rfl⟩; rcases h with ⟨m, hm⟩; omega), add_zero]
      rw [show b = 2 ^ a * c from rfl, hfac2, add_comm] at htp
      exact htp
    · exfalso
      have hpP : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hp_dvd_b : p ∣ 2 ^ a * c := Nat.dvd_of_mem_primeFactors hp
      have hp_not_2a : ¬ p ∣ 2 ^ a := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hpP Nat.prime_two).mp (hpP.dvd_of_dvd_pow h))
      have hp_dvd_c : p ∣ c := (hpP.dvd_mul.mp hp_dvd_b).resolve_left hp_not_2a
      have hfacp : b.factorization p = c.factorization p := by
        rw [show b = 2 ^ a * c from rfl, Nat.factorization_mul h2a0 hc0, Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd hp_not_2a, zero_add]
      rw [hfacp] at htp
      have hpp_dvd : p ^ c.factorization p ∣ c := Nat.ordProj_dvd c p
      have hpp_le : p ^ c.factorization p ≤ c := Nat.le_of_dvd hc.pos hpp_dvd
      have ht_le : t ≤ 1 + p ^ c.factorization p := Nat.le_of_dvd (by omega) htp
      omega
  · right
    exact (htP.prime.dvd_finsetProd_iff _).mp htprod

end Scratch1052R3H1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H1_R3.H2 := Scratch1052R3H1.r3_h2
