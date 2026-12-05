import Mathlib

open AlgebraicGeometry CategoryTheory

namespace OMA.S_mo_385835

universe u

/-- The arc functor of the affine scheme `X = Spec A` evaluated at a commutative ring `R`:
the `Spec R⟦t⟧`-points of `X`, i.e. the ring homomorphisms `A → R⟦t⟧`.
A ring map `g : R → S` acts by `PowerSeries.map g`. -/
abbrev ArcPoints (A : Type u) [CommRing A] (R : CommRingCat.{u}) : Type u :=
  A →+* PowerSeries R

/-- Question: Bhatt shows that `R ↦ X(R⟦t⟧)` is an fpqc sheaf on rings; for `X = Spec A` with
`A` a complete local `ℂ`-algebra (not of finite type), is this functor representable by a
scheme `Y`?  Answer: yes, and no finiteness hypothesis on `A` is needed: for every commutative
ring `A` there is a scheme `Y` together with bijections `Hom(Spec R, Y) ≃ Hom(A, R⟦t⟧)` that are
natural in the ring `R`, i.e. `Y` represents the functor `R ↦ (Spec A)(R⟦t⟧)` on the category of
commutative rings. -/
theorem main :
    ∀ (A : Type u) [CommRing A],
     
    ∃ (Y : Scheme.{u}) (e : ∀ R : CommRingCat.{u}, (Spec R ⟶ Y) ≃ ArcPoints A R),
      ∀ (R S : CommRingCat.{u}) (g : R ⟶ S) (y : Spec R ⟶ Y),
        e S (Spec.map g ≫ y) = (PowerSeries.map g.hom).comp (e R y) := by
  sorry

end OMA.S_mo_385835
