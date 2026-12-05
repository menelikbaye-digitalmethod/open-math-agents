import Mathlib

namespace OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3

open AlgebraicGeometry CategoryTheory Order TopologicalSpace
open scoped AlgebraicGeometry BigOperators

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

def IsProjectiveOver {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) : Prop :=
  ∃ (N : ℕ) (i : X ⟶ Proj (projectiveGrading K N)),
    IsClosedImmersion i ∧ i ≫ projectiveBase K N = f

/-- The ground field embeds in each local ring through the structure morphism. -/
def stalkConstants {K : Type} [Field K] {X : Scheme} (f : X ⟶ FieldSpec K) (x : X) :
    K →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop ≫
    X.presheaf.germ ⊤ x (by trivial)).hom

abbrev RationalTopForms {K : Type} [Field K] {X : Scheme} [IsIntegral X]
    (f : X ⟶ FieldSpec K) (d : ℕ) :=
  letI : Algebra K X.functionField := (stalkConstants f (genericPoint X)).toAlgebra
  ⋀[X.functionField]^d Ω[X.functionField⁄K]

def rationalForm {K : Type} [Field K] {X : Scheme} [IsIntegral X]
    (f : X ⟶ FieldSpec K) {d : ℕ} (v : Fin d → X.functionField) : RationalTopForms f d :=
  letI : Algebra K X.functionField := (stalkConstants f (genericPoint X)).toAlgebra
  exteriorPower.ιMulti X.functionField d (fun i => KaehlerDifferential.D K X.functionField (v i))

/-- At a codimension-one point, the differentials of local étale coordinates form a basis. -/
def AreDifferentialCoordinates {K : Type} [Field K] {X : Scheme}
    (f : X ⟶ FieldSpec K) {d : ℕ} (x : X) (v : Fin d → X.presheaf.stalk x) : Prop :=
  let R := X.presheaf.stalk x
  letI : Algebra K R := (stalkConstants f x).toAlgebra
  ∃ b : Module.Basis (Fin d) R Ω[R⁄K], ∀ i, b i = KaehlerDifferential.D K R (v i)

/-- Order of a rational top differential relative to a local basis of top differentials. -/
def HasFormOrder {K : Type} [Field K] {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ FieldSpec K) {d : ℕ} (ω : RationalTopForms f d) (x : X) (k : ℤ) : Prop :=
  ∃ (u : X.functionField) (v : Fin d → X.presheaf.stalk x),
    u ≠ 0 ∧ AreDifferentialCoordinates f x v ∧
    ω = u • rationalForm f (fun i => algebraMap (X.presheaf.stalk x) X.functionField (v i)) ∧
    Scheme.ord u x = k

/-- Local equations of a Cartier divisor and the unit ratios on pairwise overlaps. -/
structure CartierData (X : Scheme) [IsIntegral X] where
  size : ℕ
  U : Fin size → X.Opens
  nonempty : ∀ i, Nonempty (U i)
  covers : (⨆ i, U i) = ⊤
  equation : Fin size → X.functionFieldˣ
  transition : ∀ i j, (Γ(X, U i ⊓ U j))ˣ
  compatible : ∀ i j (h : Nonempty (↥(U i ⊓ U j))),
    (@Scheme.germToFunctionField X _ (U i ⊓ U j) h) (transition i j).val =
      (equation j).val / (equation i).val

def IsCanonicalMultiple {K : Type} [Field K] {X : Scheme} [IsIntegral X]
    [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K) {d : ℕ}
    (ω : RationalTopForms f d) (m : ℕ) (L : CartierData X) : Prop :=
  ∀ x : X, coheight x = 1 → ∀ i, x ∈ L.U i →
    ∃ k : ℤ, HasFormOrder f ω x k ∧ Scheme.ord (L.equation i).val x = (m : ℤ) * k

def pullbackFunction {X Y : Scheme} [IsIntegral X] [IsIntegral Y]
    (g : Y ⟶ X) (h : g (genericPoint Y) = genericPoint X) :
    X.functionField →+* Y.functionField :=
  (eqToHom (congrArg (fun z : X => X.presheaf.stalk z) h.symm) ≫
    g.stalkMap (genericPoint Y)).hom

/-- A positive multiple of each prime Weil divisor has Cartier local equations. -/
def IsQFactorial (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] : Prop :=
  ∀ x : X, coheight x = 1 →
    ∃ (m : ℕ) (L : CartierData X), 0 < m ∧
      ∀ y : X, coheight y = 1 → ∀ i, y ∈ L.U i →
        (y = x → Scheme.ord (L.equation i).val y = (m : ℤ)) ∧
        (y ≠ x → Scheme.ord (L.equation i).val y = 0)

/-- Terminality for the canonical divisor. Discrepancies of exceptional
prime divisors on smooth proper birational models are strictly positive. -/
def IsTerminal {K : Type} [Field K] {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ FieldSpec K) {d : ℕ} (v : Fin d → X.functionField) (m : ℕ) (L : CartierData X) :
    Prop :=
  ∀ (Y : Scheme) [IsIntegral Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ X) (h : g (genericPoint Y) = genericPoint X),
    IsProper g → Smooth (g ≫ f) → Function.Bijective (pullbackFunction g h) →
    ∀ y : Y, coheight y = 1 → 2 ≤ coheight (g y) → ∀ i, g y ∈ L.U i →
      ∃ k : ℤ, HasFormOrder (g ≫ f) (rationalForm (g ≫ f) (pullbackFunction g h ∘ v)) y k ∧
        Scheme.ord (pullbackFunction g h (L.equation i).val) y < (m : ℤ) * k

structure ProjectiveVariety (K : Type) [Field K] where
  X : Scheme
  integral : IsIntegral X
  noetherian : IsLocallyNoetherian X
  base : X ⟶ FieldSpec K
  projective : IsProjectiveOver base
  normal : ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

local instance {K : Type} [Field K] (V : ProjectiveVariety K) : IsIntegral V.X :=
  V.integral

local instance {K : Type} [Field K] (V : ProjectiveVariety K) : IsLocallyNoetherian V.X :=
  V.noetherian

structure TerminalVariety (K : Type) [Field K] (d : ℕ) where
  V : ProjectiveVariety K
  dimension : topologicalKrullDim V.X = (d : WithBot ℕ∞)
  qFactorial : IsQFactorial V.X
  v : Fin d → V.X.functionField
  nonzero : rationalForm V.base v ≠ 0
  multiple : ℕ
  positive : 0 < multiple
  canonical : CartierData V.X
  canonical_spec : IsCanonicalMultiple V.base (rationalForm V.base v) multiple canonical
  terminal : IsTerminal V.base v multiple canonical

/-- The morphism is an isomorphism on a dense open containing every
codimension-one point on both sides. -/
def IsSmallBirational {X Y : Scheme} (f : X ⟶ Y) : Prop :=
  ∃ U : Y.Opens, Dense (U : Set Y) ∧ IsIso (f ∣_ U) ∧
    (∀ y : Y, coheight y = 1 → y ∈ U) ∧
    (∀ x : X, coheight x = 1 → f x ∈ U)

/-- A nonconstant smooth projective parametrization of a curve in a fiber. -/
def IsContractedCurve {K : Type} [Field K] (V W : ProjectiveVariety K)
    (f : V.X ⟶ W.X) {C : Scheme} (c : C ⟶ FieldSpec K) (g : C ⟶ V.X) : Prop :=
  Smooth c ∧ IsProper c ∧ topologicalKrullDim C = 1 ∧ g ≫ V.base = c ∧
    (∃ x y : C, g x ≠ g y) ∧
    ∃ p : FieldSpec K ⟶ W.X, p ≫ W.base = 𝟙 _ ∧ g ≫ f = c ≫ p

/-- Degree on a smooth projective curve, taking a rational section equal
to a Cartier frame on one nonempty preimage of a trivializing open. -/
def HasDegree {X C : Scheme} [IsIntegral X] [IsIntegral C] [IsLocallyNoetherian C]
    (L : CartierData X) (g : C ⟶ X) (e : ℤ) : Prop :=
  ∃ i₀ : Fin L.size, Nonempty (g ⁻¹ᵁ L.U i₀) ∧
    ∃ o : C → ℤ, (Function.support o).Finite ∧
      (∀ y : C, coheight y ≠ 1 → o y = 0) ∧
      (∀ y : C, coheight y = 1 → ∀ i, g y ∈ L.U i →
        ∃ h : Nonempty (g ⁻¹ᵁ (L.U i₀ ⊓ L.U i)),
          letI := h
          o y = Scheme.ord (C.germToFunctionField (g ⁻¹ᵁ (L.U i₀ ⊓ L.U i))
            (g.app (L.U i₀ ⊓ L.U i) (L.transition i₀ i).val)) y) ∧
      ∑ᶠ y, o y = e

/-- The relative numerical divisor space is generated by the nonzero
canonical class, as witnessed by the degrees on contracted curves. -/
def RelativePicardOne {K : Type} [Field K] (V W : ProjectiveVariety K)
    (f : V.X ⟶ W.X) (L : CartierData V.X) : Prop :=
  (∃ (C : Scheme) (hc : IsIntegral C) (hn : IsLocallyNoetherian C)
      (c : C ⟶ FieldSpec K) (g : C ⟶ V.X) (e : ℤ),
      letI := hc
      letI := hn
      IsContractedCurve V W f c g ∧ HasDegree L g e ∧ e ≠ 0) ∧
    ∀ D : CartierData V.X, ∃ a : ℚ,
      ∀ (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C]
        (c : C ⟶ FieldSpec K) (g : C ⟶ V.X), IsContractedCurve V W f c g →
        ∃ e e' : ℤ, HasDegree L g e ∧ HasDegree D g e' ∧ (e' : ℚ) = a * (e : ℚ)

def HasRelativeDegreeSign {K : Type} [Field K] (V W : ProjectiveVariety K)
    (f : V.X ⟶ W.X) (L : CartierData V.X) (sign : ℤ) : Prop :=
  ∀ (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (c : C ⟶ FieldSpec K)
    (g : C ⟶ V.X), IsContractedCurve V W f c g →
    ∃ e : ℤ, HasDegree L g e ∧ 0 < sign * e

/-- An elementary canonical flip between terminal projective varieties. -/
def IsFlip {K : Type} [Field K] {d : ℕ} (A B : TerminalVariety K d) : Prop :=
  ∃ (W : ProjectiveVariety K) (f : A.V.X ⟶ W.X) (g : B.V.X ⟶ W.X),
    f ≫ W.base = A.V.base ∧ g ≫ W.base = B.V.base ∧
    IsProper f ∧ IsProper g ∧ IsSmallBirational f ∧ IsSmallBirational g ∧
    RelativePicardOne A.V W f A.canonical ∧ RelativePicardOne B.V W g B.canonical ∧
    HasRelativeDegreeSign A.V W f A.canonical (-1) ∧
    HasRelativeDegreeSign B.V W g B.canonical 1

/-- The ordinary termination conjecture for elementary flips in dimensions
greater than three. -/
theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K] (d : ℕ), 4 ≤ d →
    ¬ ∃ X : ℕ → TerminalVariety K d, ∀ i : ℕ, IsFlip (X i) (X (i + 1)) := by
  sorry

end

end OMA.S_wp_are_infinite_sequences_of_flips_possible_in_dimensions_greater_than_3
