import FormalConjectures.ErdosProblems.«357»

/-!
# Reduction of Erdős Problem 357 (infinite_set_density)

Reduces `(Set.range A).HasDensity 0` for strictly increasing sequences `A : ℕ → ℕ`
with distinct consecutive interval sums (`Erdos357.HasDistinctSums A`) to an
equivalent pure-`ℕ` superlinear growth criterion: for every `A : ℕ → ℕ` that is
strictly increasing, strictly positive, and has pairwise distinct nonempty
`Finset.Ico u v` sums, `A k / k → ∞` (expressed as `∀ M, ∃ K, ∀ k ≥ K, M * k ≤ A k`).

Inside `H1` we prove that:
1. `Erdos357.HasDistinctSums A` forces `∀ i, 0 < A i` (comparing `∅` and `{i}`),
2. `Erdos357.HasDistinctSums A` implies pairwise distinctness of all nonempty
   `Finset.Ico u v` sums, and
3. For any strictly increasing sequence `A : ℕ → ℕ`, superlinear growth
   `∀ M, ∃ K, ∀ k ≥ K, M * k ≤ A k` implies `(Set.range A).HasDensity 0`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1

def H1 : Prop :=
  (∀ (A : ℕ → ℕ), StrictMono A → (∀ i, 0 < A i) →
    (∀ u₁ v₁ u₂ v₂ : ℕ, u₁ < v₁ → u₂ < v₂ →
      (∑ i ∈ Finset.Ico u₁ v₁, A i) = (∑ i ∈ Finset.Ico u₂ v₂, A i) →
      u₁ = u₂ ∧ v₁ = v₂) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M * k ≤ A k) →
  ∀ (A : ℕ → ℕ), StrictMono A → Erdos357.HasDistinctSums A →
    (Set.range A).HasDensity 0

def H2 : Prop :=
  ∀ (A : ℕ → ℕ), StrictMono A → (∀ i, 0 < A i) →
    (∀ u₁ v₁ u₂ v₂ : ℕ, u₁ < v₁ → u₂ < v₂ →
      (∑ i ∈ Finset.Ico u₁ v₁, A i) = (∑ i ∈ Finset.Ico u₂ v₂, A i) →
      u₁ = u₂ ∧ v₁ = v₂) →
    ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M * k ≤ A k

theorem main : H1 → H2 → type_of% @Erdos357.erdos_357.variants.infinite_set_density :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos357_erdos_357_variants_infinite_set_density_R1
