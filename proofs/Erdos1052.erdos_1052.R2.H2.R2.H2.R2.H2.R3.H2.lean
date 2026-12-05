import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3
import Mathlib

/-!
# Erdos1052.erdos_1052.R2.H2.R2.H2.R2.H2.R3.H2

Shortened from the previously accepted proof by removing declarations it does not use.
-/

namespace Scratch1052R2H2

open scoped BigOperators

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ (2 * (2 ^ a * c)) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h
    omega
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

private lemma two_mul_dvd_of_odd_prime_pair {q p r : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hdiv : p * r ∣ 1 + q) :
    2 * (p * r) ∣ 1 + q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by
    rcases hqodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  exact (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv

theorem r3_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          (p ≠ r ∧ edge q p ∧ edge q r) ∨ (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q) := by
  intro c hc _ a S b u _ _ hsub hS hbal edge q hq p r hp hr hdiv hgt
  have hp_gt : max 2 c < p := lt_of_lt_of_le hgt (min_le_left p r)
  have hr_gt : max 2 c < r := lt_of_lt_of_le hgt (min_le_right p r)
  have hpS : p ∈ S := prime_dvd_support_of_gt hc hq hp hp_gt hS hbal (dvd_trans (dvd_mul_right p r) hdiv)
  have hrS : r ∈ S := prime_dvd_support_of_gt hc hq hr hr_gt hS hbal (dvd_trans (dvd_mul_left r p) hdiv)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have h2pr : 2 * (p * r) ∣ 1 + q :=
    two_mul_dvd_of_odd_prime_pair (hS q hq).1 hq3 hp hr (by omega) (by omega) hdiv
  have hep : edge q p := ⟨hpS, dvd_trans (dvd_mul_right p r) hdiv⟩
  have her : edge q r := ⟨hrS, dvd_trans (dvd_mul_left r p) hdiv⟩
  by_cases hpr : p = r
  · right
    refine ⟨hpr, hep, ?_⟩
    subst hpr
    simpa [sq] using h2pr
  · exact Or.inl ⟨hpr, hep, her⟩

end Scratch1052R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R3.H2 := Scratch1052R2H2.r3_h2
