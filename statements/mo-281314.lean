import Mathlib

/-!
# Finite Flat Group Schemes are Syntomic

Source: https://mathoverflow.net/questions/281314 (Rijul Saini, 16 September 2017)
Credit: @sobrien032

Question (MathOverflow 281314, Rijul Saini, 16 September 2017). "Let $G$ be a group scheme which is
finite and flat over a base $S$. Then is $G$ always syntomic over $S$, i.e. is $G$ a local complete
intersection over $S$? This reduces immediately to the case where $S = \text{Spec} \ k$, where $k$
is a field (by considering the fibres). Here it is well known to be true for the case where $k$ is
perfect. Does it hold in general?"

`main` states the affirmative answer.

Definitions and conventions:
* A group scheme over a base scheme `S` is a morphism `f : G ⟶ S` equipped with a group object
  structure `GrpObj (Over.mk f)` in the slice category `Over S` (matching Mathlib's
  `AlgebraicGeometry/Group`).
* In arithmetic and algebraic geometry, a "finite flat group scheme" over an arbitrary base `S`
  standardly means a finite locally free group scheme, i.e. finite (`IsFinite f`), flat (`Flat f`),
  and locally of finite presentation (`LocallyOfFinitePresentation f`); see Stacks Project
  Tag 02K9 and the comments on the question. Over a locally Noetherian base or a field, finite
  already implies locally of finite presentation, and the question's own reduction to fibers relies
  on finite presentation because syntomic morphisms are by definition locally of finite
  presentation.
* `IsRelativeGlobalCompleteIntersection φ` formalizes Stacks Project Tag 00SW: a ring homomorphism
  `φ : R →+* A` such that `A` is `R`-isomorphic to `R[x₁, ..., xₙ] / (f₁, ..., f_c)` where for
  every prime `p` of `R` and every prime `q` of `κ(p)[x₁, ..., xₙ]` containing the images of
  `f₁, ..., f_c`, those images form a regular sequence (`RingTheory.Sequence.IsRegular`) in the
  Noetherian local ring `κ(p)[x₁, ..., xₙ]_q` (which in a Noetherian ring is equivalent to
  Koszul-regularity in `κ(p)[x₁, ..., xₙ]`, Stacks Project Tag 062F).
* `IsSyntomic f` formalizes Stacks Project Tag 01UB: every point `x : X` has affine open
  neighborhoods `V ⊆ X` of `x` and `U ⊆ S` of `f x` with `V ≤ f ⁻¹ᵁ U` such that
  `(f.appLE U V e).hom` is a relative global complete intersection (which is equivalent to
  Stacks Project Tag 01UB / Tag 01U8, since every syntomic ring map is locally a relative global
  complete intersection).
* The question's informal remarks about reducing to fibers and the known perfect-field case are
  not stated separately, as `main` states the full general-base claim directly.
-/

namespace OMA.S_mo_281314

open AlgebraicGeometry CategoryTheory

universe u

/-- A ring homomorphism `φ : R →+* A` is a relative global complete intersection
(Stacks Project Tag 00SW) if `A` is `R`-isomorphic to `R[x₁, ..., xₙ] / (f₁, ..., f_c)` where
on every fiber `κ(p)[x₁, ..., xₙ]` the images of `f₁, ..., f_c` form a regular sequence at every
prime ideal containing them. -/
def IsRelativeGlobalCompleteIntersection {R A : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) : Prop :=
  ∃ (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) R)
    (e : (MvPolynomial (Fin n) R ⧸ Ideal.span (Set.range f)) ≃+* A),
    (∀ r, e (Ideal.Quotient.mk _ (MvPolynomial.C r)) = φ r) ∧
    ∀ (p : Ideal R) [p.IsPrime] (q : Ideal (MvPolynomial (Fin n) p.ResidueField)) [q.IsPrime],
      Ideal.span (Set.range (fun i ↦ MvPolynomial.map (algebraMap R p.ResidueField) (f i))) ≤ q →
      RingTheory.Sequence.IsRegular (Localization.AtPrime q)
        ((List.ofFn f).map (algebraMap (MvPolynomial (Fin n) p.ResidueField) (Localization.AtPrime q) ∘
          MvPolynomial.map (algebraMap R p.ResidueField)))

/-- A morphism of schemes `f : X ⟶ S` is syntomic (Stacks Project Tag 01UB) if locally on the
source and target it is given by a relative global complete intersection ring homomorphism. -/
def IsSyntomic {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  ∀ x : X, ∃ (U : S.Opens) (_ : IsAffineOpen U) (V : X.Opens) (_ : IsAffineOpen V) (_ : x ∈ V)
    (e : V ≤ f ⁻¹ᵁ U), IsRelativeGlobalCompleteIntersection (f.appLE U V e).hom

/-- Every finite, flat, locally finitely presented group scheme over a base scheme `S` is
syntomic over `S`. -/
theorem main : ∀ {S G : Scheme.{u}} (f : G ⟶ S) [GrpObj (Over.mk f)]
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f], IsSyntomic f := by
  sorry

end OMA.S_mo_281314
