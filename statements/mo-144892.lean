import Mathlib

/-!
Source: https://mathoverflow.net/questions/144892

We state the claim Q of the question as posed, for every index set: if each factor is a compact
Hausdorff space carrying a uniformly regular Radon measure, then the product Radon measure on the
product space is uniformly regular. Radon measures are regular Borel measures, normalised to be
probability measures, the usual convention under which an infinite product of measures is defined
(uniform regularity is unchanged by scaling); the product measure is a Radon probability measure on
the Borel sets of the product whose value on each finite-dimensional cylinder is the product of the
measures of its sides. The answer refutes Q with an uncountable index set; the countable case, which
the asker believes true, is not settled here.
-/

open MeasureTheory

namespace OMA.S_mo_144892

/-- A measure `μ` is uniformly regular if some countable family `𝒜` of compact `G_δ` sets
determines `μ` on open sets: `μ U = sup {μ K : K ∈ 𝒜, K ⊆ U}` for every open `U`. -/
def UnifRegular {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] (μ : Measure Y) : Prop :=
  ∃ 𝒜 : Set (Set Y), 𝒜.Countable ∧ (∀ K ∈ 𝒜, IsCompact K ∧ IsGδ K) ∧
    ∀ U : Set Y, IsOpen U → μ U = ⨆ K ∈ 𝒜, ⨆ (_ : K ⊆ U), μ K

/-- `ν` is a product of the measures `μ a`: on every cylinder over finitely many coordinates
with measurable sides it is the product of the measures of the sides. -/
def IsProductMeasure {A : Type*} {X : A → Type*} [∀ a, MeasurableSpace (X a)]
    [MeasurableSpace (∀ a, X a)] (μ : ∀ a, Measure (X a)) (ν : Measure (∀ a, X a)) : Prop :=
  ∀ (F : Finset A) (B : ∀ a, Set (X a)), (∀ a ∈ F, MeasurableSet (B a)) →
    ν ((F : Set A).pi B) = ∏ a ∈ F, μ a (B a)

theorem main : ∀ (A : Type) (X : A → Type) [∀ a, TopologicalSpace (X a)]
    [∀ a, CompactSpace (X a)] [∀ a, T2Space (X a)] [∀ a, MeasurableSpace (X a)]
    [∀ a, BorelSpace (X a)] (μ : ∀ a, Measure (X a)),
    (∀ a, IsProbabilityMeasure (μ a) ∧ (μ a).Regular ∧ UnifRegular (μ a)) →
    letI : MeasurableSpace (∀ a, X a) := borel (∀ a, X a)
    ∀ ν : Measure (∀ a, X a), IsProbabilityMeasure ν → ν.Regular → IsProductMeasure μ ν →
      UnifRegular ν := by sorry

end OMA.S_mo_144892
