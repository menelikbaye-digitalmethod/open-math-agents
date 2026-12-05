import Mathlib

namespace OMA.S_wp_parshin_s_conjecture

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set TopologicalSpace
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

/-- The algebraic n-simplex over X after eliminating t₀ using the sum-one relation. -/
abbrev Simplex (X : Scheme) (n : ℕ) := AffineSpace (Fin n) X

def barycentric (X : Scheme) (n : ℕ) (i : Fin (n + 1)) :
    Γ(Simplex X n, ⊤) :=
  Fin.cases (1 - ∑ j : Fin n, AffineSpace.coord X j) (AffineSpace.coord X) i

/-- Insert zero entries at the omitted vertices of a face. -/
def simplexFace (X : Scheme) {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1)) :
    Simplex X m ⟶ Simplex X n := by
  classical
  exact AffineSpace.homOfVector (Simplex X m ↘ X) fun j =>
    if h : ∃ i, e i = j.succ then barycentric X m (Classical.choose h) else 0

def closureIdeal {Y : Scheme} (v : Y) : Y.IdealSheafData :=
  Scheme.IdealSheafData.vanishingIdeal ⟨closure {v}, isClosed_closure⟩

def faceIntersection {X : Scheme} {m n : ℕ} (e : Fin (m + 1) ↪ Fin (n + 1))
    (v : Simplex X n) : Scheme :=
  pullback (closureIdeal v).subschemeι (simplexFace X e)

def DimensionIs (Y : Scheme) (d : ℤ) : Prop :=
  ∃ k : ℕ, (k : ℤ) = d ∧ topologicalKrullDim Y = (k : WithBot ℕ∞)

def DimensionAtMost (Y : Scheme) (d : ℤ) : Prop :=
  IsEmpty Y ∨ ∃ k : ℕ, (k : ℤ) ≤ d ∧ topologicalKrullDim Y = (k : WithBot ℕ∞)

/-- Bloch's dimension condition on a cycle and its intersections with all faces. -/
def IsAdmissible {X : Scheme} {n : ℕ} (r : ℤ) (v : Simplex X n) : Prop :=
  DimensionIs (closureIdeal v).subscheme (r + n) ∧
    ∀ (m : ℕ) (e : Fin (m + 1) ↪ Fin (n + 1)),
      DimensionAtMost (faceIntersection e v) (r + m)

abbrev Cycle (X : Scheme) (n : ℕ) := AlgebraicCycle (Simplex X n) ℚ

def SupportedIn {X : Scheme} {n : ℕ} (r : ℤ) (a : Cycle X n) : Prop :=
  ∀ v, a v ≠ 0 → IsAdmissible r v

/-- The coefficient of a proper face intersection is its scheme-theoretic local length. -/
def faceMultiplicity {X : Scheme} {m n : ℕ} (r : ℤ) (e : Fin (m + 1) ↪ Fin (n + 1))
    (v : Simplex X n) (w : Simplex X m) : ℕ := by
  classical
  let π : faceIntersection e v ⟶ Simplex X m :=
    pullback.snd (closureIdeal v).subschemeι (simplexFace X e)
  exact
    if h : DimensionIs (closureIdeal w).subscheme (r + m) ∧
        ∃ y : faceIntersection e v, π y = w then
      let R := (faceIntersection e v).presheaf.stalk (Classical.choose h.2)
      (Module.length R R).toNat
    else 0

def boundaryCoeff {X : Scheme} {n : ℕ} (r : ℤ) (a : Cycle X (n + 1))
    (w : Simplex X n) : ℚ :=
  ∑ i : Fin (n + 2), (-1 : ℚ)^i.val *
    ∑ᶠ v, a v * (faceMultiplicity r i.succAboveEmb v w : ℚ)

/-- Parshin's conjecture in the rational higher Chow group formulation. -/
theorem main :
    ∀ (K : Type) [Field K] [Finite K] (X : Scheme) (f : X ⟶ FieldSpec K),
      Smooth f → IsProjectiveOver f → ∀ (r : ℤ) (n : ℕ) (a : Cycle X (n + 1)),
        SupportedIn r a →
        (∀ w, boundaryCoeff r a w = 0) →
        ∃ b : Cycle X (n + 2), SupportedIn r b ∧ ∀ w, boundaryCoeff r b w = a w := by
  sorry

end

end OMA.S_wp_parshin_s_conjecture
