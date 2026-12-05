import Mathlib

/-!
Title: Equivariant coefficient ring action on singular cohomology
Source: https://mathoverflow.net/questions/349368

Use the underlying total cup-product ring of the contravariant cohomology
functor. `E`, `Q`, and `B` represent the homotopy quotient, ordinary quotient,
and classifying space; `p` is the Borel projection and `q` is the free-action
identification. The bijectivity hypothesis formalizes the usual free-action
identification on cohomology.
-/
namespace OMA.S_mo_349368
open CategoryTheory

theorem main :
    ∀ (H : TopCatᵒᵖ ⥤ RingCat) (E Q B : TopCat) (p : E ⟶ B) (q : E ⟶ Q),
      Function.Bijective (H.map q.op) →
      ∃ M : Module (H.obj (.op B)) (H.obj (.op Q)),
        ∀ (a : H.obj (.op B)) (x : H.obj (.op Q)),
          H.map q.op (a • x) = H.map p.op a * H.map q.op x := by
  sorry

end OMA.S_mo_349368
