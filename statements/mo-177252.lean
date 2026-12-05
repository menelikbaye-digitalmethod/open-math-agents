import Mathlib
/-! # On functoriality of the Leray spectral sequence
https://mathoverflow.net/questions/177252

A sufficient geometric condition: there is a square in the reverse direction whose top map is a section of the original top map. We use the functoriality of the filtration stated in the question as an interface, so the result applies in every degree, with any functorial coefficients. -/
namespace OMA.S_mo_177252
open CategoryTheory

theorem main : ∀ (H : TopCatᵒᵖ ⥤ AddCommGrpCat) (F : (X : Arrow TopCat) → ℤ → AddSubgroup (H.obj (Opposite.op X.left))),
    (∀ {X Y : Arrow TopCat} (u : X ⟶ Y) (p : ℤ) (x : H.obj (Opposite.op Y.left)), x ∈ F Y p → H.map u.left.op x ∈ F X p) →
    ∀ {X Y : Arrow TopCat} (u : X ⟶ Y) (v : Y ⟶ X), v.left ≫ u.left = 𝟙 Y.left → ∀ p : ℤ,
    (F Y p).map (H.map u.left.op).hom = (H.map u.left.op).hom.range ⊓ F X p := by sorry
end OMA.S_mo_177252
