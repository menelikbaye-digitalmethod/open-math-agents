import Mathlib

/-!
# Global functions on a flat proper family

Source: https://mathoverflow.net/questions/325296 (rori, 2019-03-12; CC BY-SA).
Credit: @Toolbloxindex

Let $R$ be an integral domain. Let $f:X\rightarrow \mathrm{Spec}\,R$ be a flat proper morphism of schemes. Is it possible that $O_X(X)$ is not a flat $R$-module?

Conventions: The domain is a bundled commutative ring `R` with `IsDomain R`, and `R` and `X` use the same universe level. The affine spectrum is `Spec R` and morphism flatness and properness are Mathlib's `AlgebraicGeometry.Flat` and `IsProper`. The global functions are the sections over the top open of `X`. Their scalar action is induced by the inverse of `Scheme.ΓSpecIso R` followed by the pullback on global sections `f.appTop`. The predicate `RingHom.Flat` on this composite expresses flatness of the resulting `R`-module.

Not stated here: The comments' special-case remarks about normal Noetherian bases and geometrically reduced fibers over Noetherian bases, and their conditional square-zero construction.
-/

namespace OMA.S_mo_325296

open AlgebraicGeometry CategoryTheory

universe u

theorem main :
    ∃ (R : CommRingCat.{u}) (_ : IsDomain R) (X : Scheme.{u}) (f : X ⟶ Spec R),
      AlgebraicGeometry.Flat f ∧ IsProper f ∧
        ¬ RingHom.Flat ((Scheme.ΓSpecIso R).inv ≫ f.appTop).hom := by sorry

end OMA.S_mo_325296
