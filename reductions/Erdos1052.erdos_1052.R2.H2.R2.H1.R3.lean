import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2
import Mathlib

/-!
Core-and-diagonal elimination and modulo-4 exponent split for prime-pair divisors
of 2 ^ a + 1 in Erdos problem 1052.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3

lemma mem_prime_support_of_dvd {S : Finset ℕ} (hS : ∀ q ∈ S, q.Prime)
    {p : ℕ} (hp : p.Prime) (hdvd : p ∣ ∏ q ∈ S, q) : p ∈ S := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q : ℕ => q)).mp hdvd
  have heq : q = p := ((hS q hq).dvd_iff_eq hp.ne_one).mp hpq
  exact heq ▸ hq

lemma min_le_core_of_not_distinct_in_support {c : ℕ} (hc : Odd c) {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime) {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hdiv : p * r ∣ c * ∏ q ∈ S, q)
    (hnot : ¬ (p ∈ S ∧ r ∈ S ∧ p ≠ r)) : min p r ≤ c := by
  by_cases hpc : p ∣ c
  · exact (min_le_left p r).trans (Nat.le_of_dvd hc.pos hpc)
  · by_cases hrc : r ∣ c
    · exact (min_le_right p r).trans (Nat.le_of_dvd hc.pos hrc)
    · have hp_prod : p ∣ ∏ q ∈ S, q :=
        (hp.dvd_mul.mp ((dvd_mul_right p r).trans hdiv)).resolve_left hpc
      have hr_prod : r ∣ ∏ q ∈ S, q :=
        (hr.dvd_mul.mp ((dvd_mul_left r p).trans hdiv)).resolve_left hrc
      have hpS : p ∈ S := mem_prime_support_of_dvd hS hp hp_prod
      have hrS : r ∈ S := mem_prime_support_of_dvd hS hr hr_prod
      have hpr_eq : p = r := by
        by_contra hne
        exact hnot ⟨hpS, hrS, hne⟩
      subst hpr_eq
      have hcop_p : p.Coprime c := hp.coprime_iff_not_dvd.mpr hpc
      have hsq_prod : p * p ∣ ∏ q ∈ S, q :=
        (hcop_p.mul_left hcop_p).dvd_of_dvd_mul_left hdiv
      rw [← Finset.mul_prod_erase S (fun q : ℕ => q) hpS] at hsq_prod
      have hp_erase : p ∣ ∏ q ∈ S.erase p, q :=
        Nat.dvd_of_mul_dvd_mul_left hp.pos hsq_prod
      have hp_mem_erase : p ∈ S.erase p :=
        mem_prime_support_of_dvd (fun q hq => hS q (Finset.mem_of_mem_erase hq)) hp hp_erase
      exact absurd rfl (Finset.mem_erase.mp hp_mem_erase).1

/-- Distinct simple prime-pair bound on 2 ^ a + 1 for odd exponents a. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 2 = 1 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      min p r ≤ B

/-- Distinct simple prime-pair bound on 2 ^ a + 1 for exponents a congruent to 2 mod 4. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      a % 4 = 2 →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      min p r ≤ B

/-- Distinct simple prime-pair bound on 2 ^ a + 1 for exponents a divisible by 4. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      4 ∣ a →
      ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 2 ^ a + 1 → p ∈ S → r ∈ S → p ≠ r →
      min p r ≤ B

/-- Deduction of the general seed prime-pair bound from core elimination and the mod-4 cases. -/
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2.H1 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B1, hB1⟩ := h1 c hc hpow
  obtain ⟨B2, hB2⟩ := h2 c hc hpow
  obtain ⟨B3, hB3⟩ := h3 c hc hpow
  refine ⟨max c (max B1 (max B2 B3)), fun a S ha hcard hsub hS heq p r hp hr hpr => ?_⟩
  by_cases hhard : p ∈ S ∧ r ∈ S ∧ p ≠ r
  · obtain ⟨hpS, hrS, hne⟩ := hhard
    by_cases ha1 : a % 2 = 1
    · exact (hB1 a S ha hcard hsub hS heq ha1 p r hp hr hpr hpS hrS hne).trans
        ((le_max_left _ _).trans (le_max_right _ _))
    · by_cases ha2 : a % 4 = 2
      · exact (hB2 a S ha hcard hsub hS heq ha2 p r hp hr hpr hpS hrS hne).trans
          (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
      · have ha4 : 4 ∣ a := ⟨a / 4, by omega⟩
        exact (hB3 a S ha hcard hsub hS heq ha4 p r hp hr hpr hpS hrS hne).trans
          (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · have hseed : 2 ^ a + 1 ∣ c * ∏ q ∈ S, q :=
      (dvd_mul_right (2 ^ a + 1) _).trans
        (OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility (by omega) hc S heq)
    exact (min_le_core_of_not_distinct_in_support hc (fun q hq => (hS q hq).1) hp hr
      (hpr.trans hseed) hhard).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3
