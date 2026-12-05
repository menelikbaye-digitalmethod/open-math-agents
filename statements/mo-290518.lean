import Mathlib

/-!
# Representable Hom functors

Source: https://mathoverflow.net/questions/290518 (user119470, 12 January 2018)
Credit: @sobrien032

Let $X, Y, S$ be noetherian schemes, $X$ flat and quasi-projective over $S$, $Y$ projective over $S$.

> Is the hom-functor $T\mapsto\text{Hom}_T(X_T, Y_T)$ representable?
>
> If so, is the representing object quasi-projective/projective?

`main` states general scheme representability and asks for both properties of a representing
scheme, conditional on its representing the functor.

Conventions:
* A noetherian scheme is Mathlib's `AlgebraicGeometry.IsNoetherian` (locally noetherian and
  quasi-compact). Schemes and their rings are taken in the same fixed universe.
* Projective space is the base change of the integral model `Proj ℤ[x₀, …, xₙ]` with the
  usual total-degree grading. A projective morphism factors by a closed immersion into a
  finite-dimensional projective space over the base. A quasi-projective morphism factors by a
  quasi-compact open immersion into a projective scheme over the base. This uses the
  projective-space convention for projective morphisms.
* The tests are all schemes over `S`. By the pullback universal property,
  `Hom_T(X ×[S] T, Y ×[S] T)` is naturally the set of `S`-morphisms
  `X ×[S] T ⟶ Y`. The latter presentation defines the presheaf and its restriction maps.
* The graph argument for a projective source and the remark on algebraic spaces explain the
  question. They are background facts and are outside the two questions.

Jason Starr's comment on the question gives the infinitesimal obstruction to representability.
-/

namespace OMA.S_mo_290518

open AlgebraicGeometry CategoryTheory Limits

/-- The integral model of projective space with its standard total-degree grading. -/
noncomputable def integralProjectiveSpace (n : ℕ) : Scheme.{0} :=
  let G := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ
  let _ : GradedAlgebra G := MvPolynomial.gradedAlgebra
  Proj G

/-- Projective space of dimension `n` over `S`, including its structure map. -/
noncomputable def projectiveSpace (n : ℕ) (S : Scheme.{0}) : Over S :=
  Over.mk (pullback.fst (specZIsTerminal.from S)
    (specZIsTerminal.from (integralProjectiveSpace n)))

/-- Projective in the projective-space convention. -/
def IsProjective {Y S : Scheme.{0}} (g : Y ⟶ S) : Prop :=
  ∃ (n : ℕ) (j : Y ⟶ (projectiveSpace n S).left),
    IsClosedImmersion j ∧ j ≫ (projectiveSpace n S).hom = g

/-- A quasi-compact open subscheme of a projective `S`-scheme. -/
def IsQuasiProjective {X S : Scheme.{0}} (f : X ⟶ S) : Prop :=
  ∃ (Z : Scheme.{0}) (i : X ⟶ Z) (g : Z ⟶ S),
    IsOpenImmersion i ∧ QuasiCompact i ∧ IsProjective g ∧ i ≫ g = f

/-- The presheaf of morphisms between the two pullbacks over each test scheme. -/
noncomputable def homFunctor {S X Y : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) :
    (Over S)ᵒᵖ ⥤ Type :=
  (Over.pullback f ⋙ Over.map f).op ⋙ yoneda.obj (Over.mk g)

theorem main : ∀ (X Y S : Scheme.{0}) (f : X ⟶ S) (g : Y ⟶ S),
    AlgebraicGeometry.IsNoetherian X → AlgebraicGeometry.IsNoetherian Y →
    AlgebraicGeometry.IsNoetherian S → Flat f → IsQuasiProjective f → IsProjective g →
    (homFunctor f g).IsRepresentable ∧
      (∀ H : Over S, Nonempty ((homFunctor f g).RepresentableBy H) →
        IsQuasiProjective H.hom ∧ IsProjective H.hom) := by
  sorry

end OMA.S_mo_290518
