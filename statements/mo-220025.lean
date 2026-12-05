import Mathlib

/-!
# Morphisms into an open subscheme of a projective scheme along a direct limit of algebras

Source: https://mathoverflow.net/questions/220025

The question reads: Let R be a discrete valuation ring, {A_i}_{i in I} a direct system of
R-algebras and A the limit of the system. Let X be a noetherian projective scheme over Spec(R).
Suppose that there exists an open subset U of X and a morphism f : Spec(A) -> U. Then, is it true
that for all but finitely many i in I, there exists a morphism f_i : Spec(A_i) -> U such that its
composition with the natural morphism Spec(A) -> Spec(A_i) is simply f?

`OMA.S_mo_220025.main` is the affirmative claim.

## Conventions and reading choices

* **R-algebras and direct system.** All rings are commutative (we take Spec of them). An R-algebra
  is an object of the category `Under R` of Mathlib (`R : CommRingCat`), that is a commutative ring
  `A.right` with a structure map `A.hom : R ⟶ A.right`. A direct system of R-algebras indexed by `I`
  is a functor `Ai : I ⥤ Under R`, where `I` is a directed set: a nonempty preorder in which any two
  elements have an upper bound (viewed as a category). The ring `R`, the index type `I` and the
  schemes live in the same universe `u`.
* **The limit.** 'The limit of the system' is the direct limit, i.e. the colimit in the category of
  R-algebras: a cocone `A : Cocone Ai` with `IsColimit A`. So `A.pt` is the R-algebra A and
  `A.ι.app i : Ai.obj i ⟶ A.pt` are the natural maps A_i -> A; the 'natural morphism'
  Spec(A) -> Spec(A_i) is `Spec.map (A.ι.app i).right`.
* **Everything over Spec R.** The question lives in the category of schemes over `Spec R`: `X` comes
  with its structure morphism `p : X ⟶ Spec R`, `Spec A` and `Spec A_i` are schemes over `Spec R` via
  `Spec.map A.pt.hom` and `Spec.map (Ai.obj i).hom`, and the morphisms `f` and `f_i` are required to
  be morphisms of schemes over `Spec R` (`U` carries the structure morphism `U.ι ≫ p`).
* **Noetherian.** `AlgebraicGeometry.IsNoetherian X` of Mathlib (quasi-compact and locally
  noetherian).
* **Projective.** Mathlib has no projective morphisms, so the notion is defined below in the usual
  way of Hartshorne (II.4): the structure morphism `p : X ⟶ Spec R` is projective if it is a closed
  immersion `X ⟶ ℙⁿ_R` into projective n-space followed by the structure morphism of `ℙⁿ_R`, where
  `ℙⁿ_R = Proj R[x_0, ..., x_n]` (standard grading). For a base `Spec R` this agrees with the
  definitions of EGA II and of the Stacks project.
* **For all but finitely many.** For a general directed set `I` the phrase cannot be read
  literally. Example: `I = ℕ ∪ {⊤}`, `A_n = R` for `n ∈ ℕ` (identity transition maps), `A_⊤ = R[t]`;
  then `A = A_⊤ = R[t]`, and for `X = ℙ¹_R`, `U = 𝔸¹_R`, `f = id` no `f_n` exists for any `n ∈ ℕ`
  (an R-point of `𝔸¹_R` is an element of `R`, which cannot map to `t`). So the phrase is read as
  'for all sufficiently large i': there is `i₀` such that for every `i ≥ i₀` a morphism `f_i`
  exists. For `I = ℕ` (the case of sequences in the motivation) this is exactly 'for all but
  finitely many i'.

## Remark

The claim is an instance of the continuity of morphisms into a scheme locally of finite
presentation along cofiltered limits of affine schemes (EGA IV 8.8.2, Stacks 01ZC). The hypotheses
of the question (discrete valuation ring, noetherian, projective) are kept as stated.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace OMA.S_mo_220025

/-- The standard grading of the polynomial ring `R[x_0, ..., x_n]` by total degree, as a graded
ring (in Mathlib this is only a non-global definition). -/
noncomputable instance instGradedRingMvPolynomial (n : ℕ) (R : Type u) [CommRing R] :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
  MvPolynomial.gradedAlgebra

/-- Projective `n`-space over `R`: `ℙⁿ_R = Proj R[x_0, ..., x_n]`. -/
noncomputable def ProjectiveSpace (R : CommRingCat.{u}) (n : ℕ) : Scheme.{u} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- The structure morphism `ℙⁿ_R ⟶ Spec R`: the map `Proj R[x_0, ..., x_n] ⟶ Spec R[x_0, ..., x_n]_0`
of Mathlib followed by `Spec` of the inclusion `R ⟶ R[x_0, ..., x_n]_0` of the constants into the
degree zero part. -/
noncomputable def ProjectiveSpace.toSpec (R : CommRingCat.{u}) (n : ℕ) :
    ProjectiveSpace R n ⟶ Spec R :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap R (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0)))

/-- A morphism `p : X ⟶ Spec R` is projective (Hartshorne, II.4): it factors as a closed immersion
`i : X ⟶ ℙⁿ_R` for some `n`, followed by the structure morphism `ℙⁿ_R ⟶ Spec R`. -/
def IsProjectiveMorphism {R : CommRingCat.{u}} {X : Scheme.{u}} (p : X ⟶ Spec R) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ ProjectiveSpace R n),
    IsClosedImmersion i ∧ i ≫ ProjectiveSpace.toSpec R n = p

theorem main :
    ∀ (R : CommRingCat.{u}) [IsDomain R] [IsDiscreteValuationRing R]
      (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I]
      (Ai : I ⥤ Under R) (A : Cocone Ai), IsColimit A →
      ∀ (X : Scheme.{u}) (p : X ⟶ Spec R) [AlgebraicGeometry.IsNoetherian X],
        IsProjectiveMorphism p →
      ∀ (U : X.Opens) (f : Spec A.pt.right ⟶ (U : Scheme.{u})),
        f ≫ U.ι ≫ p = Spec.map A.pt.hom →
      ∃ i₀ : I, ∀ i : I, i₀ ≤ i →
        ∃ fi : Spec (Ai.obj i).right ⟶ (U : Scheme.{u}),
          Spec.map (A.ι.app i).right ≫ fi = f ∧ fi ≫ U.ι ≫ p = Spec.map (Ai.obj i).hom := by
  sorry

end OMA.S_mo_220025
