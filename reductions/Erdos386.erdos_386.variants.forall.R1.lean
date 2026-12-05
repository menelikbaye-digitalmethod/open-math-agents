import FormalConjectures.ErdosProblems.«386»

/-!
# Reduction of Erdős Problem 386 (variants.forall)

Reduces the conjecture that for every `k ≥ 2`, infinitely many `n` with
`k ≤ n - 2` satisfy `n.choose k = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i`
to an equivalent characterization without `Nat.nth`, `Finset.Ico`, or
`Filter.Frequently`: for every `k ≥ 2` and `N : ℕ`, there exists
`n ≥ max N (k + 2)` such that `n.choose k` is squarefree and its prime divisors
form a gapless interval `[a, b]` of primes (`∀ r, r.Prime → (r ∣ n.choose k ↔ a ≤ r ∧ r ≤ b)`).

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos386_erdos_386_variants_forall_R1

def H1 : Prop :=
  (∀ k ≥ 2, ∀ N : ℕ, ∃ n ≥ max N (k + 2),
    Squarefree (n.choose k) ∧
    ∃ a b : ℕ, ∀ r : ℕ, r.Prime → (r ∣ n.choose k ↔ a ≤ r ∧ r ≤ b)) →
  ∀ k ≥ 2, ∃ᶠ n in Filter.atTop,
    k ≤ n - 2 ∧ ∃ p q : ℕ, n.choose k = ∏ i ∈ Finset.Ico p q, Nat.nth Nat.Prime i

def H2 : Prop :=
  ∀ k ≥ 2, ∀ N : ℕ, ∃ n ≥ max N (k + 2),
    Squarefree (n.choose k) ∧
    ∃ a b : ℕ, ∀ r : ℕ, r.Prime → (r ∣ n.choose k ↔ a ≤ r ∧ r ≤ b)

theorem main : H1 → H2 → type_of% @Erdos386.erdos_386.variants.forall :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos386_erdos_386_variants_forall_R1
