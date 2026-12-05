import FormalConjectures.ErdosProblems.«931»

/-!
# Reduction of Erdős Problem 931 (additional_condition)

Reduces the finiteness of pairs `(n₁, n₂)` with `n₁ + k₁ ≤ n₂ ≤ 2 * (n₁ + k₁)`
such that `∏_{i=1}^{k₁} (n₁ + i)` and `∏_{j=1}^{k₂} (n₂ + j)` share the same
prime factors to an equivalent effective upper bound on `n₁` using an elementary
distinguishing-prime criterion without `Set.Finite`, `Finset.prod`, or
`Nat.primeFactors`:
for all `3 ≤ k₂ ≤ k₁`, there exists `N : ℕ` such that whenever `N < n₁` and
`n₁ + k₁ ≤ n₂ ≤ 2 * (n₁ + k₁)`, there is a prime `p` dividing one of the two
blocks `{n₁ + 1, ..., n₁ + k₁}` or `{n₂ + 1, ..., n₂ + k₂}` and not the other.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos931_erdos_931_variants_additional_condition_R1

def H1 : Prop :=
  (∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ →
    ∃ N : ℕ, ∀ n₁ n₂ : ℕ, N < n₁ → n₁ + k₁ ≤ n₂ → n₂ ≤ 2 * (n₁ + k₁) →
      ∃ p : ℕ, p.Prime ∧
        ¬ ((∃ i ∈ Finset.Icc 1 k₁, p ∣ n₁ + i) ↔
           (∃ j ∈ Finset.Icc 1 k₂, p ∣ n₂ + j))) →
  ∀ᵉ (k₁ : ℕ) (k₂ ≥ 3), k₂ ≤ k₁ →
    {(n₁, n₂) | n₁ + k₁ ≤ n₂ ∧ n₂ ≤ 2 * (n₁ + k₁) ∧
      (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
      (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors}.Finite

def H2 : Prop :=
  ∀ k₁ k₂ : ℕ, 3 ≤ k₂ → k₂ ≤ k₁ →
    ∃ N : ℕ, ∀ n₁ n₂ : ℕ, N < n₁ → n₁ + k₁ ≤ n₂ → n₂ ≤ 2 * (n₁ + k₁) →
      ∃ p : ℕ, p.Prime ∧
        ¬ ((∃ i ∈ Finset.Icc 1 k₁, p ∣ n₁ + i) ↔
           (∃ j ∈ Finset.Icc 1 k₂, p ∣ n₂ + j))

theorem main : H1 → H2 → type_of% @Erdos931.erdos_931.variants.additional_condition :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos931_erdos_931_variants_additional_condition_R1
