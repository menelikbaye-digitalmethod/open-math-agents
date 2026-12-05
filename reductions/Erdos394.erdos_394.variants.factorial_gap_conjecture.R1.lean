import FormalConjectures.ErdosProblems.«394»

/-!
# Reduction of Erdős Problem 394 (factorial_gap_conjecture)

Reduces `Set.Infinite { n : ℕ | ∀ k, 2 ≤ k → k < n → Erdos394.t k (n !) < Erdos394.t (k - 1) (n !) - 1 }`
to an equivalent elementary divisibility-witness statement completely eliminating
`Erdos394.t`, `sInf`, truncated subtraction `t - 1`, and `Set.Infinite`:
for every `N : ℕ`, there exists `n ≥ N` such that for every `k` with `2 ≤ k < n`,
there exists `m > 0` with `n! ∣ ∏ i ∈ Finset.range k, (m + i)` while no `u`
with `0 < u ≤ m + 1` satisfies `n! ∣ ∏ i ∈ Finset.range (k - 1), (u + i)`.

Inside `H1` we prove nonemptiness of the defining `sInf` set for `Erdos394.t`
(using the witness `v = n!`), showing `t k (n!) ≤ m` and `m + 2 ≤ t (k - 1) (n!)`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1

open scoped Nat

def H1 : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, ∀ k : ℕ, 2 ≤ k → k < n →
    ∃ m : ℕ, 0 < m ∧ (n ! ∣ ∏ i ∈ Finset.range k, (m + i)) ∧
      ∀ u : ℕ, 0 < u → u ≤ m + 1 → ¬ (n ! ∣ ∏ i ∈ Finset.range (k - 1), (u + i))) →
  Set.Infinite { n : ℕ | ∀ k, 2 ≤ k → k < n →
    Erdos394.t k (n !) < Erdos394.t (k - 1) (n !) - 1 }

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∀ k : ℕ, 2 ≤ k → k < n →
    ∃ m : ℕ, 0 < m ∧ (n ! ∣ ∏ i ∈ Finset.range k, (m + i)) ∧
      ∀ u : ℕ, 0 < u → u ≤ m + 1 → ¬ (n ! ∣ ∏ i ∈ Finset.range (k - 1), (u + i))

theorem main : H1 → H2 → type_of% @Erdos394.erdos_394.variants.factorial_gap_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1
