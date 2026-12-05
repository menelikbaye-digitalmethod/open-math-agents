import Mathlib

/-!
# Two other variants of Arhangel'skii's Problem

Source: https://mathoverflow.net/questions/457036 (Santi Spadaro, CC BY-SA 4.0).
Credit: @jeremyfo

The source: a space is linearly Lindelöf if every open cover which is well ordered by
containment has a countable subcover. A space has points G_δ when every point is the
intersection of countably many open sets. QUESTION 1: is there in ZFC a Hausdorff linearly
Lindelöf space with points G_δ and cardinality larger than the continuum?

`main` states that such a space exists, as Question 1 asks. A negative answer is a proof of
the negation of `main`.

Reading choices, where the source leaves something implicit:
* An open cover is well ordered by containment when it is a chain for inclusion in which
  every nonempty subfamily has a least member.
* In ZFC: `main` is the existence statement in Lean with its standard axioms, with no
  set-theoretic hypothesis added.
* The space is taken in `Type`, which contains types of cardinality larger than the continuum.

Not stated here: Question 2 of the source, which asks whether the existence of a
first-countable such space is consistent.
-/

namespace OMA.S_mo_457036

/-- Linearly Lindelöf: every open cover which is well ordered by containment has a countable
subcover. -/
def LinearlyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    IsChain (· ⊆ ·) 𝒰 →
    (∀ 𝒲 : Set (Set X), 𝒲 ⊆ 𝒰 → 𝒲.Nonempty → ∃ W ∈ 𝒲, ∀ V ∈ 𝒲, W ⊆ V) →
    ∃ 𝒱 : Set (Set X), 𝒱 ⊆ 𝒰 ∧ 𝒱.Countable ∧ ⋃₀ 𝒱 = Set.univ

/-- Points G_δ: every point is the intersection of countably many open sets. -/
def PointsGδ (X : Type) [TopologicalSpace X] : Prop :=
  ∀ x : X, IsGδ ({x} : Set X)

theorem main :
    ∃ (X : Type) (_ : TopologicalSpace X),
      T2Space X ∧ LinearlyLindelof X ∧ PointsGδ X ∧
        Cardinal.continuum < Cardinal.mk X := by
  sorry

end OMA.S_mo_457036
