import Mathlib

/-!
# Triangulated subcategories contain cones of composites

Daniel K. Nakano, Kent B. Vashaw, and Milen T. Yakimov,
*On the spectrum and support theory of a finite tensor category*, Lemma 6.1.3.
https://arxiv.org/abs/2112.11170

In a triangulated category, if the cones of two composable morphisms belong
to a triangulated subcategory, so does the cone of their composite. The
triangles in the statement specify arbitrary choices of all three cones.
-/

namespace OMA.S_arxiv_2112_11170

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

theorem main : ∀ {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C]
    (I : ObjectProperty C) [I.IsTriangulated] [I.IsClosedUnderIsomorphisms]
    {X Y Z A B D : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (a : Y ⟶ A) (a' : A ⟶ X⟦(1 : ℤ)⟧)
    (b : Z ⟶ B) (b' : B ⟶ Y⟦(1 : ℤ)⟧)
    (d : Z ⟶ D) (d' : D ⟶ X⟦(1 : ℤ)⟧)
    (hf : Triangle.mk f a a' ∈ distTriang C)
    (hg : Triangle.mk g b b' ∈ distTriang C)
    (hfg : Triangle.mk (f ≫ g) d d' ∈ distTriang C)
    (hA : I A) (hB : I B), I D := by
  sorry

end OMA.S_arxiv_2112_11170
