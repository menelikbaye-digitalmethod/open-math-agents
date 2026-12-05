import Mathlib

/-!
# MathOverflow 443476

Source: https://mathoverflow.net/questions/443476

Let `A` be a finite-dimensional algebra and `D(A)` its unbounded
derived category of modules. Suppose a finitely generated `A`-module
`N` has the property that, for every complex `X` of finitely generated
`A`-modules, vanishing of `Hom_{D(A)}(N, X[t])` for all `t : ℤ`
implies that `X` is acyclic. If `Y` is a complex of arbitrary
`A`-modules, does the same vanishing imply that `Y` is acyclic?
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex DerivedCategory

namespace OMA.S_mo_443476

universe u

/-- The object of `D(A)` associated to a module placed in degree zero. -/
noncomputable def moduleInDerived
    (A : Type u) [Ring A] [HasDerivedCategory (ModuleCat.{u} A)]
    (N : ModuleCat.{u} A) : DerivedCategory (ModuleCat.{u} A) :=
  DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} A) 0).obj N)

/-- Vanishing of all derived Homs from `N` into shifts of a complex. -/
def HomVanishes
    (A : Type u) [Ring A] [HasDerivedCategory (ModuleCat.{u} A)]
    (N : ModuleCat.{u} A) (X : CochainComplex (ModuleCat.{u} A) ℤ) : Prop :=
  ∀ (t : ℤ) (f : moduleInDerived A N ⟶ (DerivedCategory.Q.obj X)⟦t⟧), f = 0

/-- If a finitely generated module `N` over a finite-dimensional
algebra detects acyclicity of complexes of finitely generated modules
via vanishing of derived Homs, does it also detect acyclicity of
arbitrary complexes? -/
theorem main :
    ∀ (k A : Type u) [Field k] [Ring A] [Algebra k A] [Module.Finite k A]
      [HasDerivedCategory (ModuleCat.{u} A)]
      (N : ModuleCat.{u} A) [Module.Finite A N],
      (∀ (X : CochainComplex (ModuleCat.{u} A) ℤ),
        (∀ n : ℤ, Module.Finite A (X.X n)) →
          HomVanishes A N X → X.Acyclic) →
        ∀ (Y : CochainComplex (ModuleCat.{u} A) ℤ),
          HomVanishes A N Y → Y.Acyclic := by
  sorry

end OMA.S_mo_443476
