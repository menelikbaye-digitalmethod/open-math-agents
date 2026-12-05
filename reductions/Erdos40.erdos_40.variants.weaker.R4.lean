import FormalConjectures.ErdosProblems.«40»

-- Credit: @Oceanswave

open Filter
open scoped Classical

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R4

/-- Lossless pure-`ℕ` reduction of Erdős Problem #40 (weaker variant):
replaces the real diverging weight `g : ℕ → ℝ`, `Tendsto g atTop atTop`, `=O[atTop]`, `Real.sqrt`,
`Set.ncard`, `sumRep`, `Filter.limsup`, and `ℕ∞` with an unbounded positive sequence `g : ℕ → ℕ`
such that any `A : Set ℕ` satisfying `N ≤ (C * g N * |A ∩ [1, N]|)^2` eventually has unbounded
ordered pair representations `a + (n - a) = n` in `A`. -/
def H1 : Prop :=
  (∃ g : ℕ → ℕ, (∀ n, 1 ≤ g n) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n) ∧
      ∀ A : Set ℕ,
        (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀,
          N ≤ (C * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2) →
        ∀ K : ℕ, ∃ n : ℕ, K ≤ ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card) →
  ∃ g : ℕ → ℝ, Tendsto g atTop atTop ∧ Erdos40.Erdos40For g

/-- Pure-`ℕ` diverging-weight additive representation conjecture. -/
def H2 : Prop :=
  ∃ g : ℕ → ℕ, (∀ n, 1 ≤ g n) ∧ (∀ M : ℕ, ∃ N : ℕ, ∀ n ≥ N, M ≤ g n) ∧
    ∀ A : Set ℕ,
      (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀,
        N ≤ (C * g N * ((Finset.Icc 1 N).filter (· ∈ A)).card) ^ 2) →
      ∀ K : ℕ, ∃ n : ℕ, K ≤ ((Finset.range (n + 1)).filter fun a => a ∈ A ∧ n - a ∈ A).card

theorem main : H1 → H2 → type_of% @Erdos40.erdos_40.variants.weaker :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos40_erdos_40_variants_weaker_R4
