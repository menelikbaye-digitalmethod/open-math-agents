import Mathlib

/-!
# Expressing ternary operations by unary and binary operations

Source: https://mathoverflow.net/questions/495303
Credit: @marcusbuffett

We use the function-composition reading of fundamentally ternary: the
available unary and binary primitives may be arbitrary operations on the
same underlying set. A term may reuse its input variables. Under this
reading every ternary operation is representable, even on finite sets where
an injective encoding of a pair by one element is usually unavailable.
-/

namespace OMA.S_mo_495303

inductive Term (A : Type) : Type
  | var : Fin 3 → Term A
  | unary : (A → A) → Term A → Term A
  | binary : (A → A → A) → Term A → Term A → Term A

def Term.run {A : Type} (x : Fin 3 → A) : Term A → A
  | .var i => x i
  | .unary f s => f (run x s)
  | .binary f s t => f (run x s) (run x t)

theorem main : ∀ (A : Type) (f : (Fin 3 → A) → A),
    ∃ t : Term A, ∀ x, t.run x = f x := by sorry

end OMA.S_mo_495303
