import Mathlib

/-!
# The pro-discrete space of quasicomponents of a topological space

Source: https://mathoverflow.net/questions/442553
Credit: @harryxo

Zhen Lin asks whether the canonical map from the quotient space of quasicomponents of a
topological space to the inverse limit of its discrete quotients is always a homeomorphism.
The question also asks for a class of spaces on which it is a homeomorphism.

Formalization notes:
* The quasicomponent relation means agreement of membership in every clopen subset. Lean
  gives the resulting quotient its quotient topology.
* A discrete quotient is Mathlib's setoid with open classes. These are exactly the
  equivalence relations in the concrete description in the question.
* The inverse limit is the subtype of compatible families in the product of these discrete
  quotients, carrying the subspace topology. The canonical map sends a quasicomponent
  to its class in each discrete quotient.
* The answer states that compact spaces give a homeomorphism and that in general
  surjectivity can fail.
-/

namespace OMA.S_mo_442553

open Set

universe u

/-- Points in the same quasicomponent are indistinguishable by clopen sets. -/
def quasicomponentSetoid (X : Type u) [TopologicalSpace X] : Setoid X where
  r x y := ∀ U : Set X, IsClopen U → (x ∈ U ↔ y ∈ U)
  iseqv := ⟨fun _ _ _ => Iff.rfl, fun h U hU => (h U hU).symm,
    fun h₁ h₂ U hU => (h₁ U hU).trans (h₂ U hU)⟩

/-- The topological inverse limit over all discrete quotients. -/
abbrev ProDiscrete (X : Type u) [TopologicalSpace X] :=
  { a : (Q : DiscreteQuotient X) → Q //
    ∀ (A B : DiscreteQuotient X) (h : A ≤ B), DiscreteQuotient.ofLE h (a A) = a B }

/-- The compatible family of classes containing a given point. -/
def pointFamily {X : Type u} [TopologicalSpace X] (x : X) : ProDiscrete X :=
  ⟨fun Q => Q.proj x, fun _ _ h => DiscreteQuotient.ofLE_proj h x⟩

/-- The canonical map out of the space of quasicomponents. -/
def canonical {X : Type u} [TopologicalSpace X] :
    Quotient (quasicomponentSetoid X) → ProDiscrete X :=
  Quotient.lift pointFamily (by
    intro x y h
    apply Subtype.ext
    funext Q
    exact ((h _ (Q.isClopen_preimage {Q.proj x})).mp rfl).symm)

theorem main :
    (∀ (X : Type u) [TopologicalSpace X] [CompactSpace X],
      ∃ e : Quotient (quasicomponentSetoid X) ≃ₜ ProDiscrete X,
        (e : Quotient (quasicomponentSetoid X) → ProDiscrete X) = canonical) ∧
    (∃ (X : Type) (_ : TopologicalSpace X), ¬ Function.Surjective (canonical (X := X))) := by
  sorry

end OMA.S_mo_442553
