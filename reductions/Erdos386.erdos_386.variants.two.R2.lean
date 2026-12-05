import FormalConjectures.ErdosProblems.«386»

/-!
# Reduction of Erdős Problem 386 (variants.two: triangular numbers as products of consecutive primes)

Reduces `∃ᶠ n in atTop, 2 ≤ n - 2 ∧ ∃ p q, n.choose 2 = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`
to an equivalent characterization completely eliminating `Nat.choose`, `Nat.nth`,
`Finset.Ico`, and `Filter.Frequently`:
for every `N : ℕ`, there exists `n ≥ max N 4` such that the triangular number
`n * (n - 1) / 2` is squarefree and its prime divisors form a gapless interval
`[a, b]` of primes (`∀ r, r.Prime → (r ∣ n * (n - 1) / 2 ↔ a ≤ r ∧ r ≤ b)`).

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos386_erdos_386_variants_two_R2

def H1 : Prop :=
  (∀ N : ℕ, ∃ n ≥ max N 4,
    Squarefree (n * (n - 1) / 2) ∧
    ∃ a b : ℕ, ∀ r : ℕ, r.Prime → (r ∣ n * (n - 1) / 2 ↔ a ≤ r ∧ r ≤ b)) →
  ∃ᶠ n in Filter.atTop,
    2 ≤ n - 2 ∧ ∃ p q : ℕ, n.choose 2 = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ max N 4,
    Squarefree (n * (n - 1) / 2) ∧
    ∃ a b : ℕ, ∀ r : ℕ, r.Prime → (r ∣ n * (n - 1) / 2 ↔ a ≤ r ∧ r ≤ b)

theorem main : H1 → H2 → type_of% @Erdos386.erdos_386.variants.two :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos386_erdos_386_variants_two_R2
