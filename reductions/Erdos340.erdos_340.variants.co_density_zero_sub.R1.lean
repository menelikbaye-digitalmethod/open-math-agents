import FormalConjectures.ErdosProblems.«340»

namespace OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1

open scoped Pointwise Classical

/--
Reduces Erdős Problem 340 (`co_density_zero_sub`: `A - A` contains all natural numbers outside
a set of asymptotic density `0`) to a pure-`ℕ` density-zero bound on positive missing differences
`n ∈ Finset.Ico 1 N` satisfying `∀ i d, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n`,
eliminating the existential witness `S : Set ℕ`, `HasDensity 0`, `ℝ`, `Tendsto`, and pointwise
set subtraction.
-/
def H1 : Prop :=
  (∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    K * ((Finset.Ico 1 N).filter (fun n =>
      ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n)).card ≤ N) →
  ∃ S : Set ℕ, S.HasDensity 0 ∧
    ∀ n ∈ Sᶜ, n ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon

def H2 : Prop :=
  ∀ K : ℕ, 1 ≤ K → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    K * ((Finset.Ico 1 N).filter (fun n =>
      ∀ i d : ℕ, 1 ≤ d → Finset.greedySidon (i + d) ≠ Finset.greedySidon i + n)).card ≤ N

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants.co_density_zero_sub :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos340_erdos_340_variants_co_density_zero_sub_R1
