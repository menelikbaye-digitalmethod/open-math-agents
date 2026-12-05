import Mathlib

/-!
# Countably compact non-compact perfect spaces

Source: https://mathoverflow.net/questions/330084 (Santi Spadaro, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a space is countably compact if every infinite set has an accumulation point. A
space is perfect if every closed set is a countable intersection of open sets. Under MA + ¬CH
every countably compact perfect regular space is compact (Weiss). QUESTION: is it true under
MA + ¬CH that every countably compact perfect Hausdorff space is compact?

`main` states the positive answer as an implication: if Martin's Axiom holds and the continuum
hypothesis fails, then every countably compact perfect Hausdorff space is compact.

Reading choices, where the source leaves something implicit:
* Martin's Axiom is taken in its standard form: for every nonempty partial order with the
  countable chain condition and every family of fewer than continuum many dense subsets, there
  is a filter which meets every member of the family. Two elements are compatible when they
  have a common lower bound, a dense subset contains an element below every element, and a
  filter is a nonempty upward closed subset in which any two elements have a common lower
  bound in the subset. The partial orders are taken in `Type`; this loses nothing, since
  Martin's Axiom follows from its restriction to partial orders of size less than the
  continuum.
* The failure of the continuum hypothesis is `ℵ₁ < 𝔠`.
* An accumulation point of a set `A` is a point every neighbourhood of which contains a point
  of `A` other than itself (Mathlib's `AccPt x (Filter.principal A)`).
-/

namespace OMA.S_mo_330084

universe u

/-- Two elements of a partial order are compatible: they have a common lower bound. -/
def Compatible {P : Type} [PartialOrder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- The countable chain condition for a partial order: every antichain (set of pairwise
incompatible elements) is countable. -/
def CCC (P : Type) [PartialOrder P] : Prop :=
  ∀ A : Set P, (∀ p ∈ A, ∀ q ∈ A, p ≠ q → ¬ Compatible p q) → A.Countable

/-- `D` is dense in the partial order: every element has an element of `D` below it. -/
def IsDenseIn {P : Type} [PartialOrder P] (D : Set P) : Prop :=
  ∀ p : P, ∃ q ∈ D, q ≤ p

/-- `G` is a filter of the partial order: nonempty, upward closed, and any two of its elements
have a common lower bound in `G`. -/
def IsFilterOn {P : Type} [PartialOrder P] (G : Set P) : Prop :=
  G.Nonempty ∧ (∀ p ∈ G, ∀ q : P, p ≤ q → q ∈ G) ∧ ∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q

/-- Martin's Axiom. -/
def MartinsAxiom : Prop :=
  ∀ (P : Type) [PartialOrder P] [Nonempty P], CCC P →
    ∀ 𝒟 : Set (Set P), Cardinal.mk 𝒟 < Cardinal.continuum → (∀ D ∈ 𝒟, IsDenseIn D) →
      ∃ G : Set P, IsFilterOn G ∧ ∀ D ∈ 𝒟, (G ∩ D).Nonempty

/-- Countably compact, as in the source: every infinite set has an accumulation point. -/
def CountablyCompact (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ A : Set X, A.Infinite → ∃ x : X, AccPt x (Filter.principal A)

/-- Perfect: every closed set is a countable intersection of open sets. -/
def Perfect (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F → IsGδ F

theorem main :
    MartinsAxiom → Cardinal.aleph 1 < Cardinal.continuum →
      ∀ (X : Type u) [TopologicalSpace X] [T2Space X],
        CountablyCompact X → Perfect X → CompactSpace X := by
  sorry

end OMA.S_mo_330084
