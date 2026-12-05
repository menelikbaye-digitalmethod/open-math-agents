import Mathlib

/-!
# Can we add NF to Ackermann's set theory?

Source: https://mathoverflow.net/questions/369974

Here NF comprehension is interpreted as a set-existence schema, with
NF's variables ranging over Ackermann sets.  The first premise is its
instance for the stratified formula `x = x`. The second premise is the
Ackermann set-separation instance for `x ∉ x`.
-/
namespace OMA.S_mo_369974

theorem main :
    ∀ (Class : Type) (mem : Class → Class → Prop) (isSet : Class → Prop),
      (∃ u, isSet u ∧ ∀ x, isSet x → (mem x u ↔ x = x)) →
      (∀ u, isSet u → ∃ r, isSet r ∧ ∀ x, isSet x →
        (mem x r ↔ (mem x u ∧ ¬ mem x x))) →
      False := by
  sorry

end OMA.S_mo_369974
