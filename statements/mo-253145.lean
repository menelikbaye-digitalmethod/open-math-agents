import Mathlib

/-!
# Uniform height-three posets on three labeled elements
The question asks for the number of labeled posets of uniform height three.
For three elements there are six: each is a total order. We encode the
strict relation by a Boolean function, require irreflexivity and transitivity,
require every element to lie in a three-chain, and rule out four-chains.

Source: https://mathoverflow.net/questions/253145
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_253145

def valid (r : Fin 3 → Fin 3 → Bool) : Prop :=
    (∀ x, r x x = false) ∧
    (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
    (∀ x, ∃ a b c, r a b = true ∧ r b c = true ∧ (x=a ∨ x=b ∨ x=c)) ∧
    ¬ (∃ a b c d, r a b = true ∧ r b c = true ∧ r c d = true)

instance (r : Fin 3 → Fin 3 → Bool) : Decidable (valid r) := by
  unfold valid
  infer_instance

theorem main : (Finset.univ.filter valid).card = 6 := by sorry

end OMA.S_mo_253145