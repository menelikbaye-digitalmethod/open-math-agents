import Mathlib

/-!
# Cantor's theorem

The question asks whether adding impredicativity to a predicative type-set theory allows a violation of
Cantor's theorem. Formalized here: Cantor's theorem in Lean's type theory: no map from a type to its
power set is surjective.

Source: https://mathoverflow.net/questions/496151
-/

namespace OMA.S_mo_496151

theorem main : ∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_496151
