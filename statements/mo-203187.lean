import Mathlib

/-!
# Dominating affine varieties over $k$ with affine smooth varieties over $k$

Source: https://mathoverflow.net/questions/203187 (Miles Coverdale, 17 April 2015)
Credit: @sobrien032

Question (MathOverflow 203187, Miles Coverdale, 17 April 2015). "Given a geometrically integral
affine variety $X := \mathrm{Spec}(K[X_1,\ldots, X_n])/(f_1,\ldots, f_m)$ over a possibly
imperfect field $K$, does there always exist an affine variety $\tilde{X}$ geometrically integral
and smooth (not just regular) over $K$ with a dominating rational map $f : \tilde{X} \to X$? If
not, would it help if $X$ has 'enough' rational points (say Zariski-dense in $X(K^{\mathrm{alg}})$),
or if $\mathrm{dim}(X)$ is very small?"

`main` states the affirmative answer to the main question.

Conventions and readings:
* An affine variety over a field `K` is formalized using Mathlib's scheme theory as an affine
  scheme `X` (`AlgebraicGeometry.IsAffine X`) equipped with a structure morphism
  `sX : X ⟶ Spec (CommRingCat.of K)` that is locally of finite type
  (`AlgebraicGeometry.LocallyOfFiniteType sX`). Because `X` is affine over `Spec K`, being locally
  of finite type is equivalent to `X` being of finite type over `K`, i.e., isomorphic over `Spec K`
  to `Spec (K[X_1, ..., X_n] / (f_1, ..., f_m))` for some `n, m` and polynomials `f_1, ..., f_m`
  (reading the question's `\mathrm{Spec}(K[X_1,\ldots,X_n])/(f_1,\ldots,f_m)` with the standard
  intended parenthesization `\mathrm{Spec}(K[X_1,\ldots,X_n]/(f_1,\ldots,f_m))`).
* `K` is an arbitrary field (`Field K`), with no perfection or characteristic assumption.
* "Geometrically integral over `K`" is Mathlib's `AlgebraicGeometry.GeometricallyIntegral sX`
  (every base change along `Spec L ⟶ Spec K` for a field `L` is integral).
* "Smooth (not just regular) over `K`" is Mathlib's `AlgebraicGeometry.Smooth sX'` (smoothness of
  the structure morphism over `Spec K`, not merely regularity of the scheme).
* A dominating `K`-rational map `f : X' ⤏ X` is a `Scheme.RationalMap X' X` satisfying
  `f.IsDominant` (`Scheme.RationalMap.IsDominant`) and compatibility with the structure morphisms
  over `Spec K`, stated as `f.compHom sX = sX'.toRationalMap` (equivalent to
  `Scheme.RationalMap.IsOver (Spec (CommRingCat.of K)) f`).
* The follow-up question ("If not, would it help if $X$ has 'enough' rational points (say
  Zariski-dense in $X(K^{\mathrm{alg}})$), or if $\mathrm{dim}(X)$ is very small?") is not stated
  separately: it is conditional on a negative answer to the first question (and uses informal
  phrasing "very small"), whereas `main` states that the answer to the first question is always
  affirmative without additional hypotheses.
-/

namespace OMA.S_mo_203187

open CategoryTheory AlgebraicGeometry

universe u

/-- Every geometrically integral affine variety over a (possibly imperfect) field `K` admits a
dominating `K`-rational map from a geometrically integral smooth affine variety over `K`. -/
theorem main :
    ∀ (K : Type u) [Field K] (X : Scheme.{u}) (sX : X ⟶ Spec (CommRingCat.of K)),
      IsAffine X → LocallyOfFiniteType sX → GeometricallyIntegral sX →
      ∃ (X' : Scheme.{u}) (sX' : X' ⟶ Spec (CommRingCat.of K)) (f : X' ⤏ X),
        IsAffine X' ∧ LocallyOfFiniteType sX' ∧ GeometricallyIntegral sX' ∧ Smooth sX' ∧
        f.compHom sX = sX'.toRationalMap ∧ f.IsDominant := by
  sorry

end OMA.S_mo_203187
