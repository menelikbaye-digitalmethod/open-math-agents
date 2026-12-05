import Mathlib

namespace OMA.S_wp_abundance_conjecture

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

/-- The discrepancies on smooth proper birational models are all strictly above minus one. -/
def IsKlt {K : Type} [Field K] {X : Scheme} [IsIntegral X] [IsLocallyNoetherian X]
    (f : X ⟶ FieldSpec K) {d : ℕ} (v : Fin d → X.functionField) (m : ℕ) (L : CartierData X) :
    Prop :=
  ∀ (Y : Scheme) [IsIntegral Y] [IsLocallyNoetherian Y]
    (g : Y ⟶ X) (h : g (genericPoint Y) = genericPoint X),
    IsProper g → Smooth (g ≫ f) → Function.Bijective (pullbackFunction g h) →
    ∀ y : Y, coheight y = 1 → ∀ i, g y ∈ L.U i →
      ∃ k : ℤ, HasFormOrder (g ≫ f) (rationalForm (g ≫ f) (pullbackFunction g h ∘ v)) y k ∧
        -(m : ℤ) < (m : ℤ) * k - Scheme.ord (pullbackFunction g h (L.equation i).val) y

/-- The degree on a smooth curve is the sum of the orders of a rational section.
Choose the section equal to the local generator on one nonempty pulled-back open. -/
def NonnegativeCurveDegree {X C : Scheme} [IsIntegral X] [IsIntegral C] [IsLocallyNoetherian C]
    (L : CartierData X) (g : C ⟶ X) : Prop :=
  ∃ i₀ : Fin L.size, Nonempty (g ⁻¹ᵁ L.U i₀) ∧
    ∃ o : C → ℤ, (Function.support o).Finite ∧
      (∀ y : C, coheight y ≠ 1 → o y = 0) ∧
      (∀ y : C, coheight y = 1 → ∀ i, g y ∈ L.U i →
        ∃ h : Nonempty (g ⁻¹ᵁ (L.U i₀ ⊓ L.U i)),
          letI := h
          o y = Scheme.ord (C.germToFunctionField (g ⁻¹ᵁ (L.U i₀ ⊓ L.U i))
            (g.app (L.U i₀ ⊓ L.U i) (L.transition i₀ i).val)) y) ∧
      0 ≤ ∑ᶠ y, o y

def IsNef {K : Type} [Field K] {X : Scheme} [IsIntegral X]
    (f : X ⟶ FieldSpec K) (L : CartierData X) : Prop :=
  ∀ (C : Scheme) [IsIntegral C] [IsLocallyNoetherian C] (c : C ⟶ FieldSpec K),
    Smooth c → IsProper c → topologicalKrullDim C = 1 →
    ∀ g : C ⟶ X, g ≫ f = c → NonnegativeCurveDegree L g

/-- Some positive tensor power is generated by its global sections at every point. -/
def IsSemiample {X : Scheme} [IsIntegral X] (L : CartierData X) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∀ x : X,
    ∃ (s : X.functionField) (a : ∀ i, Γ(X, L.U i)),
      (∀ i, letI := L.nonempty i
            X.germToFunctionField (L.U i) (a i) = s * (L.equation i).val ^ n) ∧
      ∃ (i : Fin L.size) (hi : x ∈ L.U i), IsUnit (X.presheaf.germ (L.U i) x hi (a i))

/-- The abundance conjecture for the canonical divisor of a projective klt variety. -/
theorem main :
    ∀ (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
      (X : Scheme) [IsIntegral X] [IsLocallyNoetherian X] (f : X ⟶ FieldSpec K),
      IsProjectiveOver f →
      (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) →
      ∀ (d : ℕ), topologicalKrullDim X = (d : WithBot ℕ∞) →
      ∀ v : Fin d → X.functionField, rationalForm f v ≠ 0 →
      ∀ (m : ℕ), 0 < m → ∀ L : CartierData X,
        IsCanonicalMultiple f (rationalForm f v) m L → IsKlt f v m L →
        IsNef f L → IsSemiample L := by
  sorry

end

end OMA.S_wp_abundance_conjecture
