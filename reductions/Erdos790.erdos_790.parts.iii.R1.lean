import FormalConjectures.ErdosProblems.«790»

open Filter

namespace OMA.R_Erdos790_erdos_790_parts_iii_R1

/-- Applying `Nat.findGreatest_spec` to `Guarantees n 0` and clearing fractional exponents
`1 - 1 / m = (m - 1) / m` eliminates `Erdos790.l`, `Guarantees`, `DistinctSubsetSumFree`,
`Nat.findGreatest`, `rpow`, and `ℝ`, reducing Erdős Problem 790(iii) to pure-`ℕ/ℤ` explicit
`n`-element integer sets whose every distinct-subset-sum-free subset `B` satisfies
`B.card ^ m < n ^ (m - 1)`. -/
def H1 : Prop :=
  (∃ m N₀ : ℕ, 2 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
      ∃ A : Finset ℤ, A.card = n ∧
        ∀ B : Finset ℤ, B ⊆ A →
          (∀ a ∈ B, ∀ S : Finset ℤ, S ⊆ B.erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a) →
          B.card ^ m < n ^ (m - 1)) →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (Erdos790.l n : ℝ) < (n : ℝ) ^ (1 - c)

/-- There exist `m ≥ 2` and `N₀` such that every `n ≥ N₀` admits an `n`-element set `A ⊆ ℤ`
whose every distinct-subset-sum-free subset `B ⊆ A` satisfies `B.card ^ m < n ^ (m - 1)`. -/
def H2 : Prop :=
  ∃ m N₀ : ℕ, 2 ≤ m ∧ ∀ n : ℕ, N₀ ≤ n →
    ∃ A : Finset ℤ, A.card = n ∧
      ∀ B : Finset ℤ, B ⊆ A →
        (∀ a ∈ B, ∀ S : Finset ℤ, S ⊆ B.erase a → 2 ≤ S.card → (∑ x ∈ S, x) ≠ a) →
        B.card ^ m < n ^ (m - 1)

theorem main : H1 → H2 → type_of% @Erdos790.erdos_790.parts.iii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos790_erdos_790_parts_iii_R1
