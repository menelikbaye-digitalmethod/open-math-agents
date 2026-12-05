import FormalConjectures.ErdosProblems.«125»

-- Credit: @Oceanswave

open scoped Pointwise Classical

namespace OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1

/-- Lossless pure-`ℕ` subset-sum counting reduction of Erdős Problem #125 (positive upper density):
replaces base-3 and base-4 `{0, 1}`-digit sets (`Nat.digits` + `List.toFinset`), pointwise `Set`
addition, `Set.upperDensity`, `Filter.limsup`, and `ℝ` with a uniform positive integer ratio `1 / c`
attained infinitely often by the counting function of sums of distinct powers of `3` and `4`. -/
def H1 : Prop :=
  (∃ c : ℕ, 1 ≤ c ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
      N ≤ c * ((Finset.range N).filter fun n =>
        ∃ s t : Finset ℕ, n = (∑ i ∈ s, 3 ^ i) + (∑ j ∈ t, 4 ^ j)).card) →
  0 < ({ x : ℕ | (Nat.digits 3 x).toFinset ⊆ {0, 1} } +
    { x : ℕ | (Nat.digits 4 x).toFinset ⊆ {0, 1} }).upperDensity

/-- Pure-`ℕ` unbounded linear counting lower bound for sums of distinct powers of `3` and `4`. -/
def H2 : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ 1 ≤ N ∧
    N ≤ c * ((Finset.range N).filter fun n =>
      ∃ s t : Finset ℕ, n = (∑ i ∈ s, 3 ^ i) + (∑ j ∈ t, 4 ^ j)).card

theorem main : H1 → H2 → type_of% @Erdos125.erdos_125.variants.positive_upper_density :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos125_erdos_125_variants_positive_upper_density_R1
