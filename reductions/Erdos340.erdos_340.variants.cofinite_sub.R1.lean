import FormalConjectures.ErdosProblems.«340»

namespace OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1

open scoped Pointwise

/--
Reduces Erdős Problem 340 (`cofinite_sub`: almost all natural numbers lie in `A - A` for the
Mian–Chowla greedy Sidon sequence `A`) to the explicit threshold statement
`∃ N₀, ∀ n ≥ N₀, ∃ i d, 1 ≤ d ∧ Finset.greedySidon (i + d) = Finset.greedySidon i + n`,
eliminating `Filter.cofinite` and pointwise set subtraction.
-/
def H1 : Prop :=
  (∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ i d : ℕ, 1 ≤ d ∧ Finset.greedySidon (i + d) = Finset.greedySidon i + n) →
  ∀ᶠ n in Filter.cofinite, n ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon

def H2 : Prop :=
  ∃ N₀ : ℕ, ∀ n ≥ N₀, ∃ i d : ℕ, 1 ≤ d ∧ Finset.greedySidon (i + d) = Finset.greedySidon i + n

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants.cofinite_sub :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos340_erdos_340_variants_cofinite_sub_R1
