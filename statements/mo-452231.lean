import Mathlib

/-!
# Ind-objects with "full support"

Source: https://mathoverflow.net/questions/452231
Credit: @bry789123-star

For a small category `C`, a presheaf `P` has full support if `P(X)` is nonempty for every
object `X`. The post lists three "easy observations", all stated here: (1) if `C` is
filtered, then `C` admits an Ind-object with full support; (2) if `C` admits an Ind-object
with full support, then `C` is directed (any two objects have arrows to a common object);
(3) if `C` is directed and some sequence `A_0, A_1, ...` of objects is cofinal (every object
has an arrow to some `A_n`), then `C` admits an Ind-object with full support. Ind-objects are
Mathlib's `IsIndObject` (filtered colimits of representables); small categories are taken
in `Type`. The post's main question (a nice characterization of such `C`) is not stated.
-/

namespace OMA.S_mo_452231

open CategoryTheory Limits Opposite

/-- `P` has full support: `P(X)` is nonempty for every object `X`. -/
def HasFullSupport {C : Type} [SmallCategory C] (P : Cᵒᵖ ⥤ Type) : Prop :=
  ∀ X : C, Nonempty (P.obj (op X))

/-- `C` is directed: any two objects admit arrows to a common object. -/
def IsDirectedCat (C : Type) [SmallCategory C] : Prop :=
  ∀ X Y : C, ∃ Z : C, Nonempty (X ⟶ Z) ∧ Nonempty (Y ⟶ Z)

theorem main : ∀ (C : Type) [SmallCategory C],
    (IsFiltered C → ∃ P : Cᵒᵖ ⥤ Type, IsIndObject P ∧ HasFullSupport P) ∧
    ((∃ P : Cᵒᵖ ⥤ Type, IsIndObject P ∧ HasFullSupport P) → IsDirectedCat C) ∧
    (IsDirectedCat C → (∃ A : ℕ → C, ∀ X : C, ∃ n : ℕ, Nonempty (X ⟶ A n)) →
      ∃ P : Cᵒᵖ ⥤ Type, IsIndObject P ∧ HasFullSupport P) := by
  sorry

end OMA.S_mo_452231
