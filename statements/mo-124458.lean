import Mathlib

/-!
# Is there in ZFC a topological space which is normal, ccc, countably compact, first countable
and non-compact?

Source: https://mathoverflow.net/questions/124458 (Mathieu Baillif, CC BY-SA 3.0).
Credit: @jeremyfo

The source: I am looking for a space as in the title. A space is ccc iff any family of
pairwise disjoint open sets is at most countable, and countably compact iff any countable open
cover has a finite subcover.

`main` states that such a space exists, as the question is asked. A negative answer is a proof
of the negation of `main`.

Reading choices, where the source leaves something implicit:
* Normal includes Hausdorff (`T4Space`), the convention of the literature the source cites.
  Without a separation axiom the question has a trivial positive answer: `ω₁` with the initial
  segments as open sets has all five properties.
* In ZFC: `main` is an existence statement in Lean with its standard axioms, with no
  set-theoretic hypothesis added.
* The members of a family of pairwise disjoint open sets are taken nonempty. This changes
  nothing: a set of pairwise disjoint sets contains the empty set at most once.
* The space is taken in `Type`. The five properties are invariant under homeomorphism.
-/

namespace OMA.S_mo_124458

/-- ccc: every family of pairwise disjoint nonempty open sets is countable. -/
def CCC (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U ∧ U.Nonempty) → 𝒰.PairwiseDisjoint id → 𝒰.Countable

/-- Countably compact: every countable open cover has a finite subcover. -/
def CountablyCompact (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), 𝒰.Countable → (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ 𝒱.Finite ∧ ⋃₀ 𝒱 = Set.univ

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T4Space X ∧ CCC X ∧ CountablyCompact X ∧ FirstCountableTopology X ∧
        ¬ CompactSpace X := by
  sorry

end OMA.S_mo_124458
