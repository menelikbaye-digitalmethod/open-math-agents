import Mathlib

/-!
# Niceness properties of quotient spaces by continuous equivalence relations

Source: https://mathoverflow.net/questions/441060
Credit: @marcusbuffett
-/

namespace OMA.S_mo_441060

open scoped BigOperators

open Set

def hit {X : Type} (R : Setoid X) (U : Set X) : Set X :=
  {x | ∃ u ∈ U, R.r x u}

theorem main : ∀ (X : Type) [TopologicalSpace X] (R : Setoid X),
    ((∀ U : Set X, IsOpen U → IsOpen (hit R U)) ↔
      IsOpenMap (Quotient.mk R)) ∧
    ((∀ C : Set X, IsClosed C → IsClosed (hit R C)) ↔
      IsClosedMap (Quotient.mk R)) ∧
    ([T1Space X] → (∀ C : Set X, IsClosed C → IsClosed (hit R C)) →
      T1Space (Quotient R)) := by
  sorry

end OMA.S_mo_441060
