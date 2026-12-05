import FormalConjectures.ErdosProblems.«876»

-- Credit: @Oceanswave

open Filter

namespace OMA.R_Erdos876_erdos_876_parts_i_R1

/-- Lossless sequence-parametrization reduction of Erdős Problem #876(i):
parametrizes the infinite sum-free set `A : Set ℕ` directly by its strictly increasing
enumeration `a : ℕ → ℕ` (`a 0 ≥ 1`), translating `IsSubsetSumFree A`, `A.Infinite`,
`Nat.nth (· ∈ A)`, `Erdos876.gap`, and `Filter.Eventually` into finite subset-sum avoidance
over `Finset.range k` and `a (k + 1) < a k + k + 1` for all `k ≥ N`. -/
def H1 : Prop :=
  (∃ (a : ℕ → ℕ) (N : ℕ), 1 ≤ a 0 ∧ StrictMono a ∧
      (∀ k : ℕ, ∀ s ⊆ Finset.range k, ∑ i ∈ s, a i ≠ a k) ∧
      (∀ k ≥ N, a (k + 1) < a k + k + 1)) →
  ∃ A : Set ℕ, A.Infinite ∧ Erdos876.IsSubsetSumFree A ∧ ∀ᶠ n : ℕ in atTop, Erdos876.gap A n < n

/-- Pure sequence form of Erdős #876(i): strictly increasing positive subset-sum-free sequence with `a(k + 1) - a(k) < k + 1` eventually. -/
def H2 : Prop :=
  ∃ (a : ℕ → ℕ) (N : ℕ), 1 ≤ a 0 ∧ StrictMono a ∧
    (∀ k : ℕ, ∀ s ⊆ Finset.range k, ∑ i ∈ s, a i ≠ a k) ∧
    (∀ k ≥ N, a (k + 1) < a k + k + 1)

theorem main : H1 → H2 → type_of% @Erdos876.erdos_876.parts.i :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos876_erdos_876_parts_i_R1
