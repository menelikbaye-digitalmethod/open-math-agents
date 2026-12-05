import Mathlib

/-!
# Commutativity of pairs of reflective localizations

Source: https://mathoverflow.net/questions/481527
Credit: @harryxo

The question asks for a criterion on two classes of morphisms under which the corresponding
reflective localization endofunctors commute. It explicitly asks for ordinary-category answers.
The source answer gives a one-sided criterion: if the endpoints of the second class are
colocal for the saturation of the first class, the first reflector preserves second-local
objects. Applying this criterion in both directions gives the criterion in `main`.

Formalization notes:
* `W.isLocal` consists of the objects orthogonal to every arrow of `W` under precomposition.
  The essential image of each reflective inclusion is required to be exactly its local objects.
* `W.isLocal.isLocal` is the class of local equivalences, the saturation tested by the
  local objects. Colocality for this class means orthogonality under postcomposition.
* Reflective localization on the original category is represented by the reflector followed by
  the inclusion. Commutativity means that the two composites are naturally isomorphic.
-/

namespace OMA.S_mo_481527

open CategoryTheory

theorem main : ∀ {C D₁ D₂ : Type*} [Category* C] [Category* D₁] [Category* D₂]
    (W₁ W₂ : MorphismProperty C) (i₁ : D₁ ⥤ C) (i₂ : D₂ ⥤ C)
    [Reflective i₁] [Reflective i₂]
    (h₁ : i₁.essImage = W₁.isLocal) (h₂ : i₂.essImage = W₂.isLocal)
    (colocal₁ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₁ f →
      W₂.isLocal.isLocal.isColocal X ∧ W₂.isLocal.isLocal.isColocal Y)
    (colocal₂ : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W₂ f →
      W₁.isLocal.isLocal.isColocal X ∧ W₁.isLocal.isLocal.isColocal Y),
    Nonempty (((reflector i₁ ⋙ i₁) ⋙ (reflector i₂ ⋙ i₂)) ≅
      ((reflector i₂ ⋙ i₂) ⋙ (reflector i₁ ⋙ i₁))) := by
  sorry

end OMA.S_mo_481527
