import Mathlib

/-! # Adjunction algebra - is there anything similar to this in algebra?
Source: https://mathoverflow.net/questions/177630

Set adjunction on the hereditarily finite sets (the closure of the empty
set under adjoining one element) is a normalized adjunction algebra.
-/
namespace OMA.S_mo_177630

inductive IsHF : ZFSet.{0} → Prop
  | empty : IsHF ∅
  | insert {x y : ZFSet.{0}} : IsHF x → IsHF y → IsHF (insert y x)

abbrev HF := {x : ZFSet.{0} // IsHF x}

def zero : HF := ⟨∅, IsHF.empty⟩

def adj (x y : HF) : HF := ⟨insert y.val x.val, IsHF.insert x.property y.property⟩

theorem main :
    (∀ x y : HF, adj (adj x y) y = adj x y) ∧
    (∀ x y z : HF, adj (adj x y) z = adj (adj x z) y) ∧
    (∀ x y z : HF, adj (adj x y) z = adj x y → adj x z = x ∨ z = y) ∧
    (∀ x : HF, adj zero x ≠ x) := by sorry

end OMA.S_mo_177630
