import Mathlib

/-! # Logarithmic de Rham complex induced map on hypercohomology
https://mathoverflow.net/questions/160935

The criterion applies to any source in sheaves of complex vector spaces,
including the logarithmic de Rham complex. Hypercohomology is derived Hom
from the constant rank-one sheaf in degree zero.
-/
namespace OMA.S_mo_160935
open CategoryTheory
abbrev Sh (X : TopCat.{0}) := Sheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)
noncomputable def oneSheaf (X : TopCat.{0}) : Sh X :=
  (constantSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℂ)).obj (ModuleCat.of ℂ ℂ)
noncomputable abbrev Hyper {X : TopCat.{0}} [HasDerivedCategory (Sh X)]
    (K : CochainComplex (Sh X) ℤ) (n : ℤ) :=
  ((DerivedCategory.singleFunctor (Sh X) 0).obj (oneSheaf X) ⟶ (DerivedCategory.Q.obj K)⟦n⟧)

theorem main : ∀ (X : TopCat.{0}) [HasDerivedCategory (Sh X)]
    (A B : CochainComplex (Sh X) ℤ) (f : ∀ i, A.X i ⟶ B.X i),
    (∀ i : ℤ, f i ≫ B.d i (i+1) = A.d i (i+1) ≫ f (i+1)) ↔
    ∃ (F : A ⟶ B), (∀ i, F.f i = f i) ∧
      ∀ n : ℤ, ∃ h : Hyper A n →+ Hyper B n,
        ∀ a, h a = a ≫ (DerivedCategory.Q.map F)⟦n⟧' := by sorry
end OMA.S_mo_160935
