import Mathlib

/-!
# Cantor's theorem

The question asks whether true parameter-free Zermelo set theory proves Cantor's theorem. Formalized
here: Cantor's theorem itself, in the form that no map from a type to its power set is surjective.

Source: https://mathoverflow.net/questions/287656
-/

namespace OMA.S_mo_287656

theorem main : ∀ (α : Type) (f : α → Set α), ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_287656
