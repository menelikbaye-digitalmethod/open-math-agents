import Mathlib

/-!
# The Kreisel–Putnam formula is not a theorem of intuitionistic propositional calculus

Source: https://mathoverflow.net/questions/256795
Credit: @yhay81

The question opens with the claim that the formula
`(¬A → B ∨ C) → ((¬A → B) ∨ (¬A → C))`
is not a theorem of intuitionistic propositional calculus (IPC), and then asks for a
computational explanation of why the corresponding rule (Harrop's rule) is nevertheless
admissible in IPC.

The opening claim is stated here, through the algebraic semantics of IPC: a propositional
formula is a theorem of IPC iff it evaluates to `⊤` in every Heyting algebra under every
assignment of its variables (soundness and completeness of IPC for Heyting algebras). So the
claim says that the formula does not evaluate to `⊤` in all Heyting algebras; here `¬A` is the
Heyting complement `aᶜ = a ⇨ ⊥`, `→` is `⇨` and `∨` is `⊔`.

Not stated here: the admissibility of Harrop's rule and the request for a computational
explanation of it.
-/

namespace OMA.S_mo_256795

/-- The formula `(¬A → B ∨ C) → ((¬A → B) ∨ (¬A → C))` is not valid in every Heyting
algebra, hence is not a theorem of IPC. -/
theorem main :
    ¬ ∀ (H : Type) [HeytingAlgebra H] (a b c : H),
      (aᶜ ⇨ b ⊔ c) ⇨ ((aᶜ ⇨ b) ⊔ (aᶜ ⇨ c)) = ⊤ := by
  sorry

end OMA.S_mo_256795
