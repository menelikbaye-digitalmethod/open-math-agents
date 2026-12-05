import FormalConjectures.ErdosProblems.«32»

open Filter Asymptotics
open scoped Classical

namespace OMA.R_Erdos32_erdos_32_variants_log_bound_R1

/-- Comparing `Real.log N` against `Nat.log 2 N` eliminates `IsAdditiveComplementToPrimes`,
`=O[atTop]`, `Real.log`, and `ℝ`, reducing the `$50` logarithmic additive complement conjecture
(`Erdos32.erdos_32.variants.log_bound`) to a pure-`ℕ` set `A` with `|A ∩ [1, N]| ≤ C * Nat.log 2 N`
whose prime translates cover all `n ≥ N₀`. -/
def H1 : Prop :=
  (∃ (A : Set ℕ) (C N₀ : ℕ), 1 ≤ C ∧
      (∀ n : ℕ, N₀ ≤ n → ∃ p : ℕ, p.Prime ∧ ∃ a ∈ A, n = p + a) ∧
      ∀ N : ℕ, N₀ ≤ N → ((Finset.Icc 1 N).filter (fun a => a ∈ A)).card ≤ C * Nat.log 2 N) →
  ∃ A : Set ℕ, Erdos32.IsAdditiveComplementToPrimes A ∧
    (fun N => (((Finset.Icc 1 N).filter (· ∈ A)).card : ℝ)) =O[atTop] fun N => Real.log N

/-- There exist `A : Set ℕ`, `C ≥ 1`, and `N₀` such that every `n ≥ N₀` is `p + a` with `p`
prime and `a ∈ A`, and `|A ∩ [1, N]| ≤ C * Nat.log 2 N` for all `N ≥ N₀`. -/
def H2 : Prop :=
  ∃ (A : Set ℕ) (C N₀ : ℕ), 1 ≤ C ∧
    (∀ n : ℕ, N₀ ≤ n → ∃ p : ℕ, p.Prime ∧ ∃ a ∈ A, n = p + a) ∧
    ∀ N : ℕ, N₀ ≤ N → ((Finset.Icc 1 N).filter (fun a => a ∈ A)).card ≤ C * Nat.log 2 N

theorem main : H1 → H2 → type_of% @Erdos32.erdos_32.variants.log_bound :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos32_erdos_32_variants_log_bound_R1
