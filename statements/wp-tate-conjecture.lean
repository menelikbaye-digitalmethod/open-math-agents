import Mathlib

/-!
# The rational Tate conjecture

Source: https://en.wikipedia.org/wiki/Tate_conjecture
Credit: @betaww

We use the support formulation of the conjecture. In degree 2i, localization and
purity identify the kernel of restriction away from a closed subset of codimension
at least i with the span of the fundamental classes of its codimension-i geometric
components. For a closed subset defined over k, Galois permutes these finitely many
components. Averaging a coefficient vector over this finite permutation group shows
that every invariant class in the kernel is a sum of k-cycle classes with rational
ℓ-adic coefficients. Conversely, a finite cycle is supported on the union of its
components. The same calculation applies over a separable closure by invariance
of étale cohomology under purely inseparable base change.

We compute geometric cohomology on the pro-étale site of X. The separable closure
is a filtered union of finite étale extensions, so the geometric fibre and its open
subschemes are objects of that site. Restricting their representables from schemes
over X gives the usual free abelian sheaves used to compute cohomology by Ext.
The morphism induced by Spec(σ) acts by pullback. Multiplication by χ(σ)^i gives
the i-th Tate twist. Inverting ℓ amounts to killing classes annihilated by a power
of ℓ, and every rational class has an integral representative after clearing a
power of ℓ.

References: Milne, *Lectures on Étale Cohomology*, §23, Lemma 23.1 and the cycle
class construction, https://www.jmilne.org/math/CourseNotes/LEC.pdf#page=139 .
For descent see https://stacks.math.columbia.edu/tag/04KZ and
https://stacks.math.columbia.edu/tag/0H4E . For the pro-étale realization see
Bhatt–Scholze, https://arxiv.org/abs/1309.1198 .
-/

namespace OMA.S_wp_tate_conjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open scoped AlgebraicGeometry Padic ENat

universe u

noncomputable section

/-- Pro-étale cohomology evaluated on schemes over X. For a scheme W over X, restrict
the presheaf of morphisms into W to the pro-étale site, lift its universe, and take
its free abelian sheaf. Degree-n Ext from this sheaf is contravariant in W and
covariant in the coefficient sheaf. This is the construction of Mathlib's
`Sheaf.cohomologyPresheafFunctor` with restricted representables. -/
noncomputable def cohomologyFunctor (X : Scheme.{u}) (n : ℕ) :
    Sheaf (Scheme.ProEt.topology X) Ab.{u+1} ⥤ (Over X)ᵒᵖ ⥤ Ab.{u+1} :=
  Functor.flip ((uliftYoneda.{u+1} (C := Over X) ⋙
    (Functor.whiskeringLeft _ _ _).obj (Scheme.ProEt.forget X).op ⋙
    (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free ⋙
    presheafToSheaf (Scheme.ProEt.topology X) Ab.{u+1}).op ⋙ extFunctor n)

section

variable {X : Scheme.{u}}

/-- Degree-n Ext from the free abelian pro-étale sheaf of the restricted representable. -/
noncomputable abbrev cohomology (F : Sheaf (Scheme.ProEt.topology X) Ab.{u+1})
    (n : ℕ) (Y : Over X) : Ab.{u+1} :=
  ((cohomologyFunctor X n).obj F).obj (op Y)

/-- The open subscheme U of Y with its structure morphism to X. -/
noncomputable def zariskiObject (Y : Over X) (U : Y.left.Opens) : Over X :=
  Over.mk (U.ι ≫ Y.hom)

/-- The inclusion of the open subscheme as a morphism over X. -/
noncomputable def zariskiInclusion (Y : Over X) (U : Y.left.Opens) :
    zariskiObject Y U ⟶ Y :=
  Over.homMk U.ι rfl

/-- Restrict a pro-étale cohomology class along a Zariski open immersion over X. -/
noncomputable def restrictOpen (F : Sheaf (Scheme.ProEt.topology X) Ab.{u+1})
    (n : ℕ) (Y : Over X) (U : Y.left.Opens) :
    cohomology F n Y ⟶ cohomology F n (zariskiObject Y U) :=
  ((cohomologyFunctor X n).obj F).map (zariskiInclusion Y U).op

end

abbrev fieldSpec (K : Type) [Field K] : Scheme.{0} := Spec (CommRingCat.of K)

abbrev projectiveGrading (K : Type) [Field K] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K

local instance (K : Type) [Field K] (N : ℕ) :
    GradedAlgebra (projectiveGrading K N) := MvPolynomial.gradedAlgebra

/-- The structure map from projective N-space to the ground field. -/
def projectiveBase (K : Type) [Field K] (N : ℕ) :
    Proj (projectiveGrading K N) ⟶ fieldSpec K :=
  Proj.toSpecZero (projectiveGrading K N) ≫ Spec.map (CommRingCat.ofHom
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) })

def separableMap (K : Type) [Field K] : fieldSpec (SeparableClosure K) ⟶ fieldSpec K :=
  Spec.map (CommRingCat.ofHom (algebraMap K (SeparableClosure K)))

abbrev geometricObject {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ fieldSpec K) : Over X :=
  Over.mk (pullback.fst f (separableMap K))

/-- The map of the geometric fibre induced by the field automorphism σ. -/
def geometricAction {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ fieldSpec K)
    (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) :
    geometricObject f ⟶ geometricObject f := by
  let s := separableMap K
  let e := Spec.map (CommRingCat.ofHom σ.toRingEquiv.toRingHom)
  have he : e ≫ s = s := by
    change Spec.map _ ≫ Spec.map _ = _
    rw [← Spec.map_comp]
    congr 1
    ext z
    exact congrArg Subtype.val (σ.commutes z)
  let g := pullback.lift (pullback.fst f s) (pullback.snd f s ≫ e) (by
    rw [Category.assoc, he, pullback.condition])
  exact Over.homMk g (by
    change g ≫ pullback.fst f s = pullback.fst f s
    exact pullback.lift_fst ..)

private def scalarOn (T : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℤ_[ℓ]) :
    C(T, ℤ_[ℓ]) →+ C(T, ℤ_[ℓ]) where
  toFun v := ContinuousMap.const T r * v
  map_zero' := mul_zero _
  map_add' _ _ := mul_add _ _ _

/-- Multiplication by a scalar on the sheaf of continuous ℓ-adic functions. -/
def mulCoefficient (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℤ_[ℓ]) :
    X.ellAdicSheaf ℓ ⟶ X.ellAdicSheaf ℓ where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (scalarOn U.unop.left ℓ r)
    naturality := by
      intro U V g
      apply ConcreteCategory.hom_ext
      intro v
      rfl }

/-- The coefficient sheaf in the universe in which the pro-étale site has Ext. -/
abbrev coefficients (X : Scheme.{0}) (ℓ : ℕ) [Fact ℓ.Prime] :
    Sheaf (Scheme.ProEt.topology X) Ab.{1} :=
  (sheafCompose _ AddCommGrpCat.uliftFunctor.{1}).obj (X.ellAdicSheaf ℓ)

/-- Equality with zero after extension of coefficients to ℚℓ. -/
def rationallyZero {M : Type*} [AddCommGroup M] (ℓ : ℕ) (x : M) : Prop :=
  ∃ m : ℕ, ℓ ^ m • x = 0

/-- Galois invariance after the i-th Tate twist, on an integral representative. -/
def isTateClass {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ fieldSpec K)
    (ℓ i : ℕ) [Fact ℓ.Prime]
    (v : cohomology (coefficients X ℓ) (2 * i) (geometricObject f)) : Prop :=
  let F := coefficients X ℓ
  let Y := geometricObject f
  let H := cohomologyFunctor X (2 * i)
  ∀ σ : SeparableClosure K ≃ₐ[K] SeparableClosure K,
    let χ : ℤ_[ℓ] := (cyclotomicCharacter (SeparableClosure K) ℓ σ.toRingEquiv).val
    let b := (sheafCompose _ AddCommGrpCat.uliftFunctor.{1}).map (mulCoefficient X ℓ (χ ^ i))
    let pulled := ((H.obj F).map (geometricAction f σ).op) v
    rationallyZero ℓ (((H.map b).app (op Y)) pulled - v)

/-- Every Tate class is supported on a k-closed subset of codimension at least i. -/
def tateInDegree {K : Type} [Field K] {X : Scheme.{0}} (f : X ⟶ fieldSpec K)
    (ℓ i : ℕ) [Fact ℓ.Prime] : Prop :=
  let F := coefficients X ℓ
  let Y := geometricObject f
  ∀ v : cohomology F (2 * i) Y, isTateClass f ℓ i v →
    ∃ U : X.Opens, (∀ x : X, x ∉ U → (i : ℕ∞) ≤ Order.coheight x) ∧
      rationallyZero ℓ (restrictOpen F (2 * i) Y (Y.hom ⁻¹ᵁ U) v)

/-- The rational Tate conjecture for every smooth projective variety over a
field finitely generated over its prime field. -/
theorem main :
    ∀ (K : Type) [Field K] [Field.FG K] (X : Scheme.{0}) [IsIntegral X]
      (f : X ⟶ fieldSpec K) (N : ℕ) (e : X ⟶ Proj (projectiveGrading K N)),
      Smooth f → IsClosedImmersion e → e ≫ projectiveBase K N = f →
      ∀ (ℓ : ℕ) [Fact ℓ.Prime], (ℓ : K) ≠ 0 → ∀ i : ℕ, tateInDegree f ℓ i := by
  sorry

end

end OMA.S_wp_tate_conjecture
