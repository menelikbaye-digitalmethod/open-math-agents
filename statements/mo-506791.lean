import Mathlib

/-!
# The localization of integer-labelled families need not preserve coproducts

Source: https://mathoverflow.net/questions/506791
Credit: Mikhail Bondarko

The question proposes a counterexample to preservation of small coproducts by a
localization at a class containing the identities and closed under coproducts.
The category is the free coproduct completion of the reverse order on the
integers. The class is the coproduct closure of identities and unit downward
steps. The claim is that its localization fails to preserve coproducts.

Formalization notes:
* A family is a small type of indices with an integer label at each index.
  A morphism is a function on indices along which labels weakly decrease.
* The question specifies arrows from larger to smaller integers, so its unit
  step goes from i to i − 1. A coproduct of such steps and identities is exactly
  a bijection of indices under which labels decrease by at most one.
* Smallness and small coproducts are relative to the universe of the index
  types. Failure is witnessed at the countable coproduct shape.
-/

universe u

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_506791

structure Family where
  index : Type u
  label : index → ℤ

structure FamilyMap (X Y : Family.{u}) where
  toFun : X.index → Y.index
  label_le : ∀ i, Y.label (toFun i) ≤ X.label i

instance : Category.{u} Family.{u} where
  Hom := FamilyMap
  id X := ⟨id, fun _ => le_rfl⟩
  comp f g := ⟨g.toFun ∘ f.toFun, fun i => (g.label_le (f.toFun i)).trans (f.label_le i)⟩
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  assoc f g h := by cases f; cases g; cases h; rfl

def steps : MorphismProperty Family.{u} := fun X Y f =>
  Function.Bijective f.toFun ∧ ∀ i, X.label i ≤ Y.label (f.toFun i) + 1

theorem main :
    HasCoproducts.{u} Family.{u} ∧
      steps.{u}.ContainsIdentities ∧
      steps.{u}.IsStableUnderCoproducts.{u} ∧
      LocallySmall.{u} steps.{u}.Localization ∧
      ¬ PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) steps.{u}.Q := by
  sorry

end OMA.S_mo_506791
