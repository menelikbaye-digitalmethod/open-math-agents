import Mathlib

/-!
# Binary unions are effective in abelian categories

Source: MathOverflow (not formalized), https://mathoverflow.net/questions/415040
Credit: @fabiengrilleau

The question. In an abelian category, let `S` and `T` be subobjects of `M`. Form the pushout `Q`
of `S ← S ∩ T → T`; the universal property gives a morphism `Q → S ∪ T`, where `S ∪ T` is the
supremum of `S` and `T` among subobjects and `S ∩ T` the infimum. The asker does not know
whether `Q → S ∪ T` is a monomorphism, which would show that the square
`S ∩ T → S, T → S ∪ T` is a pushout (Borceux, Handbook of Categorical Algebra 2,
Proposition 1.7.4: binary unions are effective).

The statement below asserts both: the induced morphism from the pushout to `S ⊔ T` is a
monomorphism, and the square of inclusions `S ⊓ T → S`, `S ⊓ T → T`, `S → S ⊔ T`, `T → S ⊔ T`
is a pushout. `S ⊓ T` and `S ⊔ T` are Mathlib's infimum and supremum on `Subobject M`, and the
inclusions are `Subobject.ofLE`.

Provenance: no answer was posted when the page and its comments were read on 2026-11-29 UTC.
The statement below and its proof are this submission's own.
-/

universe v u

namespace OMA.S_mo_415040

open CategoryTheory Limits

theorem main : ∀ (C : Type u) [Category.{v} C] [Abelian C] (M : C) (S T : Subobject M),
    Mono (pushout.desc (Subobject.ofLE S (S ⊔ T) le_sup_left)
        (Subobject.ofLE T (S ⊔ T) le_sup_right) (by simp only [Subobject.ofLE_comp_ofLE]) :
        pushout (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right) ⟶
          ((S ⊔ T : Subobject M) : C)) ∧
      IsPushout (Subobject.ofLE (S ⊓ T) S inf_le_left) (Subobject.ofLE (S ⊓ T) T inf_le_right)
        (Subobject.ofLE S (S ⊔ T) le_sup_left) (Subobject.ofLE T (S ⊔ T) le_sup_right) := by
  sorry

end OMA.S_mo_415040
