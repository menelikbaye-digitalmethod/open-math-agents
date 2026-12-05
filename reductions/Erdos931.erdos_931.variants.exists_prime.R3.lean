import FormalConjectures.ErdosProblems.«931»

-- Reduction Erdos931.erdos_931.variants.exists_prime.R3
-- Credit: @sntntHb (thanks to @RainRat and @perturbedmuffin for task-board Bertrand/smoothness notes)

namespace OMA.R_Erdos931_erdos_931_variants_exists_prime_R3

open Finset

def H1 : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₁ < n₁ → n₁ < 100000 →
    n₁ + k₁ ≤ n₂ → n₂ < 2 * n₁ →
    (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i → p < n₁) →
    (∀ j ∈ Icc 1 k₂, ∀ p : ℕ, p.Prime → p ∣ n₂ + j → p < n₁) →
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

def H2 : Prop :=
  ∀ k₁ k₂ n₁ n₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ → k₁ < n₁ → 100000 ≤ n₁ →
    n₁ + k₁ ≤ n₂ → n₂ < 2 * n₁ →
    (∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i → p < n₁) →
    (∀ j ∈ Icc 1 k₂, ∀ p : ℕ, p.Prime → p ∣ n₂ + j → p < n₁) →
    (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors ≠ (∏ j ∈ Icc 1 k₂, (n₂ + j)).primeFactors

theorem main : H1 → H2 → type_of% @Erdos931.erdos_931.variants.exists_prime := by
  intro h1 h2 k₁ k₂ n₁ n₂ hk₁ hk₂ h₃ h₄
  by_cases hn0 : n₁ = 0
  · subst hn0; exact ⟨2, Nat.prime_two, Nat.zero_le _, by omega⟩
  by_cases h2n : 2 * n₁ ≤ n₂
  · obtain ⟨p, hp, hgt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n₁ hn0
    exact ⟨p, hp, by omega, by omega⟩
  have hk_lt : k₁ < n₁ := by omega
  by_contra hno
  have hsm1 : ∀ i ∈ Icc 1 k₁, ∀ p : ℕ, p.Prime → p ∣ n₁ + i → p < n₁ := by
    intro i hi p hp hpd
    have hi1 := (mem_Icc.1 hi).1; have hi2 := (mem_Icc.1 hi).2
    have hle : p ≤ n₂ := (Nat.le_of_dvd (by omega) hpd).trans (by omega)
    by_contra hge
    exact hno ⟨p, hp, by omega, hle⟩
  have hsm2 : ∀ j ∈ Icc 1 k₂, ∀ p : ℕ, p.Prime → p ∣ n₂ + j → p < n₁ := by
    intro j hj p hp hpd
    have hmem2 : p ∈ (∏ m ∈ Icc 1 k₂, (n₂ + m)).primeFactors := by
      refine Nat.mem_primeFactors.2 ⟨hp, dvd_trans hpd (dvd_prod_of_mem _ hj), ?_⟩
      exact prod_ne_zero_iff.2 fun m hm => by have := (mem_Icc.1 hm).1; omega
    have hmem1 : p ∈ (∏ i ∈ Icc 1 k₁, (n₁ + i)).primeFactors := h₄ ▸ hmem2
    obtain ⟨i, hi, hpi⟩ := Prime.dvd_finsetProd_iff hp.prime _ |>.1 (Nat.dvd_of_mem_primeFactors hmem1)
    exact hsm1 i hi p hp hpi
  by_cases hB : n₁ < 100000
  · exact h1 k₁ k₂ n₁ n₂ hk₂ hk₁ hk_lt hB h₃ (by omega) hsm1 hsm2 h₄
  · exact h2 k₁ k₂ n₁ n₂ hk₂ hk₁ hk_lt (by omega) h₃ (by omega) hsm1 hsm2 h₄

end OMA.R_Erdos931_erdos_931_variants_exists_prime_R3
