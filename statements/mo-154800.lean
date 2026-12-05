import Mathlib

/-! # Dedekind reals in heyting valued models
Source: https://mathoverflow.net/questions/154800 -/

namespace OMA.S_mo_154800

/-- On the canonical rationals, membership truth values of a Dedekind real
satisfy these four equations. The bounded quantifiers become joins and meets,
negation is implication to bottom, and subsethood is implicit in the domain. -/
structure IsCut {H : Type*} [Order.Frame H] (u : ℚ → H) : Prop where
  inhabited : (⨆ q, u q) = ⊤
  proper : (⨆ q, u q ⇨ ⊥) = ⊤
  rounded : ∀ q, u q = ⨆ r : {r : ℚ // q < r}, u r
  located : ∀ p q : ℚ, p < q → u p ⊔ (u q ⇨ ⊥) = ⊤

/-- An algebraic condition on the well-inside relation, with no reference to
real names: a rational scale cannot interpolate between a nonzero element
and an element strictly below top. No endpoint or join equations are required. -/
def TrivialScales (H : Type*) [Order.Frame H] : Prop :=
  ∀ a : ℚ → H, (∀ p q : ℚ, p < q → a p ⊔ (a q ⇨ ⊥) = ⊤) →
    ∀ p q : ℚ, p < q → a p = ⊤ ∨ a q = ⊥

/-- For names forced to be subsets of the canonical rationals, extensionality
computes equality by the meet of the coordinatewise bi-implications. Conversely
any such membership profile is realized by the name assigning these weights to
the canonical rationals. -/
theorem main : ∀ (H : Type*) [Order.Frame H], TrivialScales H ↔
    (∀ u v : ℚ → H, IsCut u → IsCut v →
      (⨅ q, (u q ⇨ v q) ⊓ (v q ⇨ u q)) ≠ ⊤ →
      ∃ q, (u q = ⊤ ∧ v q ≠ ⊤) ∨ (v q = ⊤ ∧ u q ≠ ⊤)) := by sorry

end OMA.S_mo_154800
