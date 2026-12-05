import Mathlib

/-!
# Latin squares of order two

Source: https://mathoverflow.net/questions/425806

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

There are exactly two labelled Latin squares of order two. This is a finite
instance of the enumeration problem, not a complexity classification.
-/
namespace OMA.S_mo_425806

def Latin2 (f : Fin 2 → Fin 2 → Fin 2) : Prop :=
  (∀ i, Function.Injective (f i)) ∧ (∀ j, Function.Injective (fun i => f i j))

instance (f : Fin 2 → Fin 2 → Fin 2) : Decidable (Latin2 f) := by
  unfold Latin2
  infer_instance

theorem main : (Finset.univ.filter Latin2).card = 2 := by
  sorry
end OMA.S_mo_425806