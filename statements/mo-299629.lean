import Mathlib

/-!
# Pure complex isomorphic to complex of free modules in derived category

Source: https://mathoverflow.net/questions/299629
Credit: @Aryan-Poonacha

Ask, quoted from the source: Suppose M is an R-module, considered as a complex concentrated in
degree 0. Let F^* be an complex consisting of free modules. Recall that F^* is called a free
resolution of M if there is a quasi-isomorphism F^* → M. Now suppose that M ≅ F^* in the
derived category of R-modules. Does this mean that F^* is a free resolution of M?
The answer on the page (a counterexample over ℤ/4) says no, so `main` states that the
implication fails: not every such F^* isomorphic to M in the derived category is a free
resolution of M.

Reading: R is any ring and F^* any ℤ-indexed cochain complex of free R-modules, with no
boundedness condition, as in the source. A free resolution is a quasi-isomorphism from F^* to
M placed in degree 0, as defined in the source. The derived category is Mathlib's
`DerivedCategory` with its standard construction.
-/

open CategoryTheory

namespace OMA.S_mo_299629

theorem main : ¬ ∀ (R : Type) [Ring R],
    letI := HasDerivedCategory.standard (ModuleCat.{0} R);
    ∀ (M : ModuleCat.{0} R) (F : CochainComplex (ModuleCat.{0} R) ℤ),
      (∀ n : ℤ, Module.Free R (F.X n)) →
      Nonempty (DerivedCategory.Q.obj F ≅ DerivedCategory.Q.obj
        ((HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M)) →
      ∃ f : F ⟶ (HomologicalComplex.single (ModuleCat.{0} R) (ComplexShape.up ℤ) 0).obj M,
        QuasiIso f := by
  sorry

end OMA.S_mo_299629
