import Mathlib

/-!
# Reversing implications between Martin's axiom, Knaster's property, and productive ccc

Source: https://mathoverflow.net/questions/345749

The two converse implications are that productive ccc implies that every ccc poset is Knaster,
and that this universal Knaster property implies Martin's axiom for aleph-one dense sets.
Conditions are ordered so that a stronger condition is smaller.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_345749

universe u

/-- Two conditions are compatible if they share a stronger condition. -/
def Compatible {P : Type u} [PartialOrder P] (p q : P) : Prop :=
  ∃ r : P, r ≤ p ∧ r ≤ q

/-- Every pairwise incompatible subset is countable. -/
def IsCCC (P : Type u) [PartialOrder P] : Prop :=
  ∀ s : Set P, s.Pairwise (fun p q => ¬ Compatible p q) → s.Countable

/-- Every uncountable subset contains an uncountable pairwise compatible subset. -/
def IsKnaster (P : Type u) [PartialOrder P] : Prop :=
  ∀ s : Set P, ¬ s.Countable →
    ∃ t : Set P, t ⊆ s ∧ ¬ t.Countable ∧ t.Pairwise Compatible

/-- The product order on two posets with ccc also has ccc. -/
def CCCIsProductive : Prop :=
  ∀ (P Q : Type u) [PartialOrder P] [PartialOrder Q],
    IsCCC P → IsCCC Q → IsCCC (P × Q)

/-- The universal Knaster principle. -/
def EveryCCCIsKnaster : Prop :=
  ∀ (P : Type u) [PartialOrder P], IsCCC P → IsKnaster P

/-- Martin's axiom for families indexed by a set of cardinality aleph-one. -/
def MartinsAxiomAlephOne : Prop :=
  ∀ (P I : Type u) [PartialOrder P] [Nonempty P],
    IsCCC P → Cardinal.mk I = Cardinal.aleph 1 →
    ∀ D : I → Set P, (∀ i p, ∃ q ∈ D i, q ≤ p) →
      ∃ G : Set P, G.Nonempty ∧ IsUpperSet G ∧
        (∀ p ∈ G, ∀ q ∈ G, ∃ r ∈ G, r ≤ p ∧ r ≤ q) ∧
        ∀ i, (G ∩ D i).Nonempty

theorem main :
    (CCCIsProductive.{u} → EveryCCCIsKnaster.{u}) ∧
      (EveryCCCIsKnaster.{u} → MartinsAxiomAlephOne.{u}) := by
  sorry

end OMA.S_mo_345749
