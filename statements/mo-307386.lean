import Mathlib

/-! # When is a bisimplicial set diagonal fibrant
https://mathoverflow.net/questions/307386 -/

open CategoryTheory
namespace OMA.S_mo_307386

abbrev BiSSet := (SimplexCategory × SimplexCategory)ᵒᵖ ⥤ Type

def diagonal : BiSSet ⥤ SSet :=
  (Functor.whiskeringLeft _ _ _).obj
    ({ obj := fun n : SimplexCategory => (n, n), map := fun f => (f, f) } :
      SimplexCategory ⥤ SimplexCategory × SimplexCategory).op

/-- A bisimplicial set is diagonal fibrant if it has the extension property
against monomorphisms whose diagonals are trivial cofibrations. In the
Kan–Quillen model structure a monomorphism is a weak equivalence precisely
when it is an anodyne extension. The diagonal preserves monomorphisms. -/
def DiagonalFibrant (X : BiSSet) : Prop :=
  ∀ (A B : BiSSet) (i : A ⟶ B), Mono i → SSet.anodyneExtensions (diagonal.map i) →
    ∀ f : A ⟶ X, ∃ g : B ⟶ X, i ≫ g = f

/-- A sufficient condition for a Moerdijk fibrant bisimplicial set to be
fibrant in the diagonal model structure is to be a retract of the right
adjoint to diagonal evaluated on a Kan complex. -/
theorem main : ∀ (X : BiSSet), SSet.KanComplex (diagonal.obj X) →
    ∀ (R : SSet ⥤ BiSSet) (_ : diagonal ⊣ R),
      (∃ (K : SSet) (_ : SSet.KanComplex K) (s : X ⟶ R.obj K) (r : R.obj K ⟶ X),
        s ≫ r = 𝟙 X) → DiagonalFibrant X := by sorry

end OMA.S_mo_307386
