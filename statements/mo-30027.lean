import Mathlib
/-! # Dispensing with Pair in the Tarski axiom system
https://mathoverflow.net/questions/30027
-/
namespace OMA.S_mo_30027
universe u
def Sub {V : Type u} (E : V → V → Prop) (a b : V) : Prop := ∀ t, E t a → E t b
/-- Replacement instance for the functional formula with parameters u,a,b which sends u to a and every other argument to b. -/
def SwitchReplacement {V : Type u} (E : V → V → Prop) : Prop := ∀ d u a b, ∃ c, ∀ t, E t c ↔ ∃ s, E s d ∧ ((s = u ∧ t = a) ∨ (s ≠ u ∧ t = b))
/-- Only the bounding and power-set closure consequences of A1,A2 are required. -/
def Bound {V : Type u} (E : V → V → Prop) : Prop := ∀ x, ∃ y, E x y ∧ ∀ z, E z y → ∃ p, E p y ∧ ∀ t, E t p ↔ Sub E t z
def Pairing {V : Type u} (E : V → V → Prop) : Prop := ∀ a b, ∃ c, ∀ t, E t c ↔ t = a ∨ t = b
theorem main : ∀ (V : Type u) [Nonempty V] (E : V → V → Prop), Bound E → SwitchReplacement E → (∀ a, (∃ t, E t a) → ∃ t, E t a ∧ ¬ ∃ s, E s a ∧ E s t) → Pairing E := by sorry
end OMA.S_mo_30027
