import Mathlib

/-!
# Function and algebraic system

Source: https://mathoverflow.net/questions/397839

Let `f : X → {1, 2, 3}` be surjective and `* : X × X → X` a binary operation such that
`f x ≠ f y → f x ≠ f (x * y) ∧ f (x * y) ≠ f y` and `f x = f y → f (x * y) = f x`. The question
calls `(X, f, *)` a box, asks what further properties boxes have, and suggests: "I think that
`*` might be commutative".

That guess is stated here: in every box the operation is commutative. The three values are
`Fin 3`.
-/

namespace OMA.S_mo_397839

/-- `(X, f, op)` is a box. -/
structure IsBox {X : Type} (f : X → Fin 3) (op : X → X → X) : Prop where
  surjective : Function.Surjective f
  of_ne : ∀ x y, f x ≠ f y → f x ≠ f (op x y) ∧ f (op x y) ≠ f y
  of_eq : ∀ x y, f x = f y → f (op x y) = f x

theorem main :
    ∀ (X : Type) (f : X → Fin 3) (op : X → X → X), IsBox f op → ∀ x y, op x y = op y x := by
  sorry

end OMA.S_mo_397839
