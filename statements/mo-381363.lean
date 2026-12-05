import Mathlib

/-!
# Is there a non-constructive dependent type theory?

Source: https://mathoverflow.net/questions/381363

Lean itself witnesses coexistence of dependent types with classical logic.
We state excluded middle together with choice for dependent families.
-/
namespace OMA.S_mo_381363

universe u v

theorem main :
    (∀ P : Prop, P ∨ ¬ P) ∧
    (∀ {ι : Type u} {β : ι → Type v},
      (∀ i, Nonempty (β i)) → Nonempty (∀ i, β i)) := by
  sorry

end OMA.S_mo_381363
