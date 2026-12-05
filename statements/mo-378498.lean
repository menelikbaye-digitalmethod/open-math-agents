import Mathlib

/-!
# subspace of the global sections of $\mathcal O$$(D)$

Source: https://mathoverflow.net/questions/378498 (user169803, 9 December 2020)
Credit: @sobrien032

Let $X$ be a smooth projective surface and $D$ an effective divisor whose complete linear
system $|D|$ is base point free and $D^2=1$. Suppose the dimension of $|D|$ is greater than
or equal to 3. Is there a subspace of the global sections of $\mathcal O$$(D)$ which is also
base point free?

`main` states the affirmative answer, with a proper subspace as in Pop's comment.

Conventions:
* A surface means an integral scheme of Krull dimension two over an algebraically closed
  field, the usual variety convention implicit in the geometric discussion. Its structure
  map is smooth and factors through a closed immersion into some projective space over
  that field. Projective space is the Proj of the polynomial ring with its total-degree grading.
* On a smooth surface the effective divisor is Cartier. `EffectiveDivisor` uses the
  equivalent description by its invertible sheaf and canonical regular section. Every chart
  of the line bundle is an open on which one section freely generates the sheaf; the
  generator restricts to a basis over every smaller open. The germ of a section's coordinate
  in such a basis is its local equation. Changing the basis multiplies the equation by a unit.
* A collection of sections is base point free if for each scheme point some section has
  unit local equation, equivalently a nonzero value in the fiber. The scalar action on
  global sections comes from the structure map to the base field. The complete system
  is the projectivization of the space of global sections, so its dimension is at least
  three exactly when that space has vector-space dimension at least four.
* `SelfIntersectionOne` expresses the self-intersection by properly intersecting
  representatives of the complete system. A nonzero section gives a Cartier divisor in
  that system. Its zero divisor has finitely many irreducible components, and a second
  section can avoid all their generic points by base point freeness and finite-union
  avoidance for proper linear subspaces over the infinite base field. For a properly
  intersecting pair, the local intersection formula and invariance under linear equivalence
  compute $D^2$ by the sum of the lengths of the local rings modulo the two local equations.
  Over the algebraically closed base field all closed points have degree one. Thus $D^2=1$
  means that a pair meets at just one closed point, at which the local quotient has length one.
  This is precisely the condition that the two equations generate the maximal ideal there
  and the unit ideal everywhere else.
* The full question is stated. The discussion about possible generalizations to other
  dimensions and schemes occurs in the comments and adds no requirement to the question.
-/

namespace OMA.S_mo_378498

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

/-- Projective space with its structure map to the base field. -/
noncomputable def projectiveSpaceOver (k : Type u) [Field k] (n : ℕ) :
    Over (Spec (.of k)) :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k
  letI : GradedRing A := MvPolynomial.gradedAlgebra
  let c : k →+* A 0 :=
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom c))

/-- A closed immersion in projective space over the given base field. -/
def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ (projectiveSpaceOver k n).left),
    IsClosedImmersion i ∧ i ≫ (projectiveSpaceOver k n).hom = f

/-- Multiplication by a proposed module generator. -/
noncomputable def generatorMap {X : Scheme} {M : X.Modules} {U : X.Opens}
    (s : Γ(M, U)) : Γ(X, U) →ₗ[Γ(X, U)] Γ(M, U) :=
  LinearMap.id.smulRight s

/-- An open neighborhood equipped with a basis of the rank-one sheaf. -/
structure LineChart {X : Scheme} (M : X.Modules) (x : X) where
  U : X.Opens
  mem : x ∈ U
  generator : Γ(M, U)
  generates : ∀ (V : X.Opens) (h : V ≤ U),
    Function.Bijective (generatorMap (M.presheaf.map (homOfLE h).op generator))

/-- A sheaf of modules that is locally free of rank one. -/
structure LineBundle (X : Scheme) where
  sheaf : X.Modules
  chart : ∀ x : X, LineChart sheaf x

/-- The coefficient of a section in the local basis, taken in the stalk. -/
noncomputable def localEquation {X : Scheme} (L : LineBundle X) (s : Γ(L.sheaf, ⊤))
    (x : X) : X.presheaf.stalk x :=
  let t := L.chart x
  let e := LinearEquiv.ofBijective (generatorMap t.generator) (by
    simpa using t.generates t.U le_rfl)
  X.presheaf.germ t.U x t.mem (e.symm (L.sheaf.presheaf.map (homOfLE le_top).op s))

/-- An effective Cartier divisor presented by a line bundle with a regular section. -/
structure EffectiveDivisor (X : Scheme) where
  bundle : LineBundle X
  sectionD : Γ(bundle.sheaf, ⊤)
  regular : ∀ x : X, localEquation bundle sectionD x ∈ nonZeroDivisors (X.presheaf.stalk x)

/-- At each point some section in the collection generates the line bundle in the stalk. -/
def BasePointFree {X : Scheme} (L : LineBundle X) (W : Set Γ(L.sheaf, ⊤)) : Prop :=
  ∀ x : X, ∃ s ∈ W, IsUnit (localEquation L s x)

/-- Self-intersection one, computed by a proper intersection in the complete system. -/
def SelfIntersectionOne {X : Scheme} (L : LineBundle X) : Prop :=
  ∃ (s t : Γ(L.sheaf, ⊤)) (p : X), s ≠ 0 ∧ t ≠ 0 ∧ IsClosed {p} ∧
    Ideal.span ({localEquation L s p, localEquation L t p} : Set _) =
      IsLocalRing.maximalIdeal (X.presheaf.stalk p) ∧
    ∀ x : X, x ≠ p → IsUnit (localEquation L s x) ∨ IsUnit (localEquation L t x)

/-- The map from the base field to global functions on the scheme. -/
noncomputable def constants {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    k →+* Γ(X, ⊤) :=
  f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

/-- There is a proper base-point-free linear subsystem. -/
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (X : Scheme.{u}) [IsIntegral X] (f : X ⟶ Spec (.of k)) (D : EffectiveDivisor X),
    Smooth f → IsProjectiveOver f → topologicalKrullDim X = 2 →
    let L := D.bundle
    letI : Module k Γ(L.sheaf, ⊤) := Module.compHom _ (constants f)
    BasePointFree L Set.univ → SelfIntersectionOne L → 4 ≤ Module.finrank k Γ(L.sheaf, ⊤) →
    ∃ W : Submodule k Γ(L.sheaf, ⊤), W < ⊤ ∧ BasePointFree L W := by
  sorry

end OMA.S_mo_378498
