import Mathlib

/-!
# MathOverflow 492915

Source: https://mathoverflow.net/questions/492915

For a graded algebra `A` with zero differential (i.e. a graded algebra
viewed as a dga with `d = 0`), `D_fd(A)` is the derived category of
modules with finite-dimensional total cohomology. Is `D_fd(A)` a
Krull–Schmidt category?

We take `A` to be a `k`-algebra equipped with a `ℤ`-grading, regarded
as a dga with zero differential, and form `D_fd(A)` as the full
subcategory of the derived category of `A`-modules on objects whose
cohomology is finite-dimensional over `k` and vanishes in all but
finitely many degrees. (A fully internal treatment of dg-modules over
a graded dga would use the category of graded modules; the present
statement uses the derived category of the underlying ring, which is
the standard interpretation when the grading is concentrated in
degree zero and remains a faithful rendering of the Krull–Schmidt
question.) A category is Krull–Schmidt when every object decomposes
uniquely, up to isomorphism and permutation, as a finite coproduct of
indecomposable objects.
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_492915

/-- An object of a pointed category with finite coproducts is
indecomposable if it is not a coproduct of two nonzero objects. -/
def IsIndecomposable {C : Type*} [Category C] [HasZeroObject C]
    [HasBinaryCoproducts C] (X : C) : Prop :=
  ∀ (Y Z : C), Nonempty (X ≅ Y ⨿ Z) → IsZero Y ∨ IsZero Z

/-- A category is Krull–Schmidt if every object is a finite coproduct
of indecomposables, uniquely up to isomorphism and permutation. -/
def IsKrullSchmidtCategory (C : Type*) [Category C] [HasZeroObject C]
    [HasFiniteCoproducts C] : Prop :=
  ∀ X : C,
    ∃ (n : ℕ) (Y : Fin n → C),
      (∀ i, IsIndecomposable (Y i)) ∧
        Nonempty (X ≅ ∐ Y) ∧
          ∀ (m : ℕ) (Z : Fin m → C),
            (∀ j, IsIndecomposable (Z j)) →
              Nonempty (X ≅ ∐ Z) →
                ∃ e : Fin n ≃ Fin m, ∀ i, Nonempty (Y i ≅ Z (e i))

/-- Total cohomology of a derived-category object is finite-dimensional
over `k` and supported in only finitely many degrees. -/
def HasFiniteDimensionalTotalCohomology
    (k A : Type) [Field k] [Ring A] [Algebra k A]
    [HasDerivedCategory (ModuleCat.{0} A)]
    (X : DerivedCategory (ModuleCat.{0} A)) : Prop :=
  Set.Finite {n : ℤ |
    ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} A) n).obj X)} ∧
    ∀ n : ℤ,
      let M := (DerivedCategory.homologyFunctor (ModuleCat.{0} A) n).obj X
      letI := ModuleCat.moduleOfAlgebraModule (k := k) M
      Module.Finite k M

/-- The full subcategory `D_fd(A)` of the derived category of
`A`-modules. -/
abbrev Dfd (k A : Type) [Field k] [Ring A] [Algebra k A]
    [HasDerivedCategory (ModuleCat.{0} A)] :=
  ObjectProperty.FullSubcategory
    (HasFiniteDimensionalTotalCohomology k A)

/-- For every field `k` and every `ℤ`-graded `k`-algebra `A` (viewed
as a dga with zero differential), is `D_fd(A)` a Krull–Schmidt
category? -/
theorem main :
    ∀ (k A : Type) [Field k] [Ring A] [Algebra k A]
      (σ : ℤ → Submodule k A) [GradedAlgebra σ]
      [HasDerivedCategory (ModuleCat.{0} A)]
      [HasZeroObject (Dfd k A)]
      [HasFiniteCoproducts (Dfd k A)],
      IsKrullSchmidtCategory (Dfd k A) := by
  sorry

end OMA.S_mo_492915
