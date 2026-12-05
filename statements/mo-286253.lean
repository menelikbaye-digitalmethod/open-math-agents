import Mathlib

/-!
# Disjoint covering number of an ideal

Source: https://mathoverflow.net/questions/286253
Credit: @jwr404

Let `X` be an uncountable Polish space and `I` a `σ`-ideal with a Borel base covering `X`
(`⋃₀ I = Set.univ`). Let `cov(I)` be the smallest cardinality of a cover of `X` by Borel sets
in `I`, and `cov_⊔(I)` be the smallest cardinality of a cover of `X` by pairwise disjoint Borel
sets in `I`. We formalize Problem 1 of the post: does `cov(I) = cov_⊔(I)` always hold?
-/

namespace OMA.S_mo_286253

open Cardinal

/-- `I` is a `σ`-ideal with a Borel base on `X` satisfying `⋃₀ I = Set.univ`. -/
def IsBorelSigmaIdeal {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (I : Set (Set X)) : Prop :=
  Set.univ ∉ I ∧
  (∀ A B : Set X, A ⊆ B → B ∈ I → A ∈ I) ∧
  (∀ f : ℕ → Set X, (∀ n, f n ∈ I) → (⋃ n, f n) ∈ I) ∧
  (∀ A ∈ I, ∃ B ∈ I, MeasurableSet B ∧ A ⊆ B) ∧
  ⋃₀ I = Set.univ

/-- The covering number `cov(I)`: smallest cardinality of a cover of `X` by Borel sets in `I`. -/
noncomputable def cov {X : Type} [MeasurableSpace X] (I : Set (Set X)) : Cardinal :=
  sInf {κ : Cardinal |
    ∃ C : Set (Set X), #C = κ ∧ (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) ∧ ⋃₀ C = Set.univ}

/-- The disjoint covering number `cov_⊔(I)`: smallest cardinality of a cover of `X` by pairwise
disjoint Borel sets in `I`. -/
noncomputable def covDisjoint {X : Type} [MeasurableSpace X] (I : Set (Set X)) : Cardinal :=
  sInf {κ : Cardinal |
    ∃ C : Set (Set X), #C = κ ∧ (∀ A ∈ C, MeasurableSet A ∧ A ∈ I) ∧
      C.PairwiseDisjoint id ∧ ⋃₀ C = Set.univ}

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X],
      Uncountable X →
      ∀ I : Set (Set X), IsBorelSigmaIdeal I → cov I = covDisjoint I := by
  sorry

end OMA.S_mo_286253
