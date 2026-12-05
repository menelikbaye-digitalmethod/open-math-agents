import Mathlib

/-!
# $\sigma$-compactness of probability measures under a refined topology

Source: https://mathoverflow.net/questions/450876
Credit: @jwr404

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_450876

open MeasureTheory

/-- A subset of a topological space is `σ`-compact if it is a countable union of compact sets. -/
def IsSigmaCompactSet {α : Type*} [TopologicalSpace α] (S : Set α) : Prop :=
  ∃ K : ℕ → Set α, (∀ n, IsCompact (K n)) ∧ S = ⋃ n, K n

/-- The set `Π(μ, ν)` of Borel probability measures on `X × Y` with marginals `μ` and `ν`. -/
def couplings {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y) :
    Set (ProbabilityMeasure (X × Y)) :=
  {π | Measure.map Prod.fst (π : Measure (X × Y)) = (μ : Measure X) ∧
       Measure.map Prod.snd (π : Measure (X × Y)) = (ν : Measure Y)}

/-- Let `X, Y ⊆ ℝ` be closed subsets with their subspace topologies, and let `τ'` be a stronger
Polish topology on `X × Y` (`τ' ≤ τ_x × τ_y` in Lean's topology order) having the same Borel
`σ`-algebra as the product topology. For any two Borel probability measures `μ ∈ P(X)` and
`ν ∈ P(Y)`, is the set of couplings `Π(μ, ν)` `σ`-compact in the weak topology induced by
bounded `τ'`-continuous functions `C_b(X × Y; τ')`? -/
theorem main :
    ∀ (X Y : Set ℝ), IsClosed X → IsClosed Y →
      ∀ (τ' : TopologicalSpace (X × Y)),
        τ' ≤ (inferInstance : TopologicalSpace (X × Y)) →
        @PolishSpace (X × Y) τ' →
        ∀ (hborel : @BorelSpace (X × Y) τ' inferInstance),
        ∀ (μ : ProbabilityMeasure X) (ν : ProbabilityMeasure Y),
          letI : TopologicalSpace (X × Y) := τ'
          letI : BorelSpace (X × Y) := hborel
          IsSigmaCompactSet (couplings μ ν) := by
  sorry

end OMA.S_mo_450876
