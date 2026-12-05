import Mathlib.ModelTheory.Order
import Mathlib.Data.Prod.Lex
import Mathlib.Order.Fin.Basic

/-!
# Self-additive partial orders

Source: https://mathoverflow.net/questions/310893
Credit: @davidNbreslauer

The ordered sum of copies of a poset indexed by a linear order is their
lexicographic product. In a partial order, the strict and non-strict order
relations define each other in first-order logic with equality.
-/

namespace OMA.S_mo_310893

open FirstOrder

/-- The specified map is an elementary embedding in the pure order language. -/
def IsElementary {A B : Type*} [PartialOrder A] [PartialOrder B] (f : A → B) : Prop :=
  letI := Language.orderStructure A
  letI := Language.orderStructure B
  ∃ e : A ↪ₑ[Language.order] B, ∀ a, e a = f a

/-- Both canonical inclusions into the ordered sum of two copies are elementary. -/
def SelfAdditive (P : Type*) [PartialOrder P] : Prop :=
  ∀ i : Fin 2, IsElementary (fun p : P => toLex (i, p))

theorem main :
    ∀ (P : Type*) [PartialOrder P], SelfAdditive P →
      ∀ (X : Type*) [LinearOrder X] (Y : Set X), Y.Nonempty →
        IsElementary (fun z : ↥Y ×ₗ P => toLex (((ofLex z).1 : X), (ofLex z).2)) := by
  sorry

end OMA.S_mo_310893
