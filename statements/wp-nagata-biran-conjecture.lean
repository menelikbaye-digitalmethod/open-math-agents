import Mathlib

namespace OMA.S_wp_nagata_biran_conjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Order TopologicalSpace
open scoped AlgebraicGeometry BigOperators Topology

noncomputable section

abbrev FieldSpec (K : Type) [Field K] : Scheme := Spec (CommRingCat.of K)

abbrev projectiveGrading (K : Type) [Field K] (N : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) K

local instance (K : Type) [Field K] (N : ℕ) :
    GradedAlgebra (projectiveGrading K N) :=
  MvPolynomial.gradedAlgebra

def projectiveBase (K : Type) [Field K] (N : ℕ) :
    Proj (projectiveGrading K N) ⟶ FieldSpec K :=
  Proj.toSpecZero (projectiveGrading K N) ≫ Spec.map (CommRingCat.ofHom
    { toFun := fun a => ⟨MvPolynomial.C a, MvPolynomial.isHomogeneous_C _ a⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) })

/-- The ground field embeds in each local ring through the structure morphism. -/
def stalkConstants {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) (x : X) :
    K →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x (by trivial)).hom

abbrev ProjectiveSpace (N : ℕ) := Proj (projectiveGrading ℂ N)

abbrev SurfacePoints {X : Scheme} (f : X ⟶ FieldSpec ℂ) :=
  Over.mk (𝟙 (FieldSpec ℂ)) ⟶ Over.mk f

abbrev pointOf {X : Scheme} {f : X ⟶ FieldSpec ℂ} (p : SurfacePoints f) : X :=
  p.left (genericPoint (FieldSpec ℂ))

/-- Degree-n polynomials modulo the polynomials vanishing at every point of the image. -/
def projectiveHilbertFunction {X : Scheme} {N : ℕ}
    (i : X ⟶ ProjectiveSpace N) (n : ℕ) : ℕ :=
  let vanishing : Submodule ℂ (projectiveGrading ℂ N n) :=
    Submodule.span ℂ {h | ∀ x : X,
      h.val ∈ (show ProjectiveSpectrum (projectiveGrading ℂ N) from i x).asHomogeneousIdeal}
  Module.finrank ℂ ((projectiveGrading ℂ N n) ⧸ vanishing)

/-- Degree from the leading coefficient of the Hilbert polynomial. -/
def HasProjectiveDegree {X : Scheme} {N : ℕ}
    (i : X ⟶ ProjectiveSpace N) (dimension d : ℕ) : Prop :=
  0 < d ∧ Tendsto (fun n : ℕ =>
    (dimension.factorial : ℝ) * (projectiveHilbertFunction i n : ℝ) / (n : ℝ) ^ dimension)
    atTop (𝓝 (d : ℝ))

/-- Hilbert–Samuel multiplicity of an integral curve at a closed point. -/
def HasLocalMultiplicity {C : Scheme} (c : C ⟶ FieldSpec ℂ) (x : C) (m : ℕ) : Prop :=
  let R := C.presheaf.stalk x
  letI : Algebra ℂ R := (stalkConstants c x).toAlgebra
  0 < m ∧ Tendsto (fun n : ℕ =>
    (Module.finrank ℂ (R ⧸ (IsLocalRing.maximalIdeal R) ^ n) : ℝ) / (n : ℝ))
    atTop (𝓝 (m : ℝ))

def HasImageMultiplicity {C X : Scheme} (f : X ⟶ FieldSpec ℂ) (i : C ⟶ X)
    (p : SurfacePoints f) (m : ℕ) : Prop :=
  (m = 0 ∧ pointOf p ∉ Set.range i) ∨
    ∃ x : C, i x = pointOf p ∧ HasLocalMultiplicity (i ≫ f) x m

/-- Ratios of curve degree to the sum of its multiplicities at the chosen points. -/
def seshadriRatios {X : Scheme} {N r : ℕ} {f : X ⟶ FieldSpec ℂ}
    (e : X ⟶ ProjectiveSpace N) (p : Fin r → SurfacePoints f) : Set ℝ :=
  {t | ∃ (C : Scheme) (i : C ⟶ X) (d : ℕ) (m : Fin r → ℕ),
    IsIntegral C ∧ topologicalKrullDim C = 1 ∧ IsClosedImmersion i ∧
    HasProjectiveDegree (i ≫ e) 1 d ∧
    (∀ j, HasImageMultiplicity f i (p j) (m j)) ∧
    0 < ∑ j, m j ∧ t = (d : ℝ) / ∑ j, (m j : ℝ)}

abbrev tupleScheme {X : Scheme} (f : X ⟶ FieldSpec ℂ) (r : ℕ) :
    Over (FieldSpec ℂ) :=
  ∏ᶜ (fun _ : Fin r => Over.mk f)

def tuplePoint {X : Scheme} {r : ℕ} {f : X ⟶ FieldSpec ℂ}
    (p : Fin r → SurfacePoints f) : (tupleScheme f r).left :=
  (Pi.lift p).left (genericPoint (FieldSpec ℂ))

/-- Nagata–Biran for large tuples of very general points on any polarized complex surface.
A very ample polarization suffices, since both sides scale by tensor powers. -/
theorem main :
    ∀ (X : Scheme) [IsIntegral X] (f : X ⟶ FieldSpec ℂ) (N : ℕ)
      (e : X ⟶ ProjectiveSpace N),
      Smooth f → topologicalKrullDim X = 2 → IsClosedImmersion e →
      e ≫ projectiveBase ℂ N = f →
      ∀ d : ℕ, HasProjectiveDegree e 2 d →
      ∃ r₀ : ℕ, 0 < r₀ ∧ ∀ r ≥ r₀,
        ∃ bad : ℕ → Set (tupleScheme f r).left,
          (∀ n, IsClosed (bad n) ∧ bad n ≠ Set.univ) ∧
          ∀ p : Fin r → SurfacePoints f, Function.Injective (fun j => pointOf (p j)) →
            tuplePoint p ∉ ⋃ n, bad n →
            sInf (seshadriRatios e p) = Real.sqrt ((d : ℝ) / r) := by
  sorry

end

end OMA.S_wp_nagata_biran_conjecture
