import Mathlib

namespace OMA.S_arxiv_2611_34528

open AlgebraicGeometry CategoryTheory MonoidalCategory MeasureTheory
open scoped CategoryTheory.MonObj BigOperators

universe u

noncomputable section

abbrev FieldSpec (K : Type u) [Field K] : Scheme.{u} := Spec (CommRingCat.of K)

abbrev KScheme (K : Type u) [Field K] := Over (FieldSpec K)

abbrev KGroup (K : Type u) [Field K] := CommGrp (KScheme K)

abbrev geometricPoint (K : Type u) [Field K] : KScheme K :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))))

abbrev Points {K : Type u} [Field K] (A : KGroup K) := geometricPoint K ⟶ A.X

abbrev Galois (K : Type u) [Field K] := Field.absoluteGaloisGroup K

def galoisAction {K : Type u} [Field K] {A : KGroup K}
    (σ : Galois K) (x : Points A) : Points A :=
  let e : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K := σ
  let σSpec : geometricPoint K ⟶ geometricPoint K :=
    Over.homMk (Spec.map (CommRingCat.ofHom e.toRingHom))
      (by
        change _ ≫ Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) = _
        rw [← Spec.map_comp]
        congr 1
        ext a
        exact e.commutes a)
  σSpec ≫ x

/-- Endomorphisms over the base field are all integer multiplication maps. -/
def HasTrivialEndomorphisms {K : Type u} [Field K] (A : KGroup K) : Prop :=
  ∀ e : A ⟶ A, ∃ n : ℤ,
    ∀ (T : KScheme K) (x : T ⟶ A.X), x ≫ e.hom.hom.hom = x ^ n

/-- Compatible bases of prime-power torsion and the matrices of the Galois action. -/
def RealizesTateAction {K : Type u} [Field K] (A : KGroup K) (g l : ℕ) [Fact l.Prime]
    (basis : ℕ → Fin (2 * g) → Points A)
    (M : Galois K → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ_[l]) : Prop :=
  (∀ n i, basis n i ^ (l ^ n) = 1) ∧
  (∀ n (x : Points A), x ^ (l ^ n) = 1 →
    ∃! v : Fin (2 * g) → ZMod (l ^ n), x = ∏ i, basis n i ^ (v i).val) ∧
  (∀ n i, basis (n + 1) i ^ l = basis n i) ∧
  (∀ σ, IsUnit (M σ).det) ∧
  ∀ σ n j, galoisAction σ (basis n j) =
    ∏ i, basis n i ^ ((PadicInt.toZModPow n) (M σ i j)).val

abbrev MatrixCoordinates (I : Type) := (I × I) ⊕ Unit

/-- Matrix coordinates together with the inverse determinant coordinate on the general linear group. -/
def matrixPoint {I : Type} [Fintype I] [DecidableEq I] {l : ℕ} [Fact l.Prime]
    (M : Matrix I I ℤ_[l]) : MatrixCoordinates I → AlgebraicClosure ℚ_[l]
  | .inl (i, j) => algebraMap ℚ_[l] (AlgebraicClosure ℚ_[l]) (M i j : ℚ_[l])
  | .inr _ => algebraMap ℚ_[l] (AlgebraicClosure ℚ_[l]) ((M.det : ℚ_[l])⁻¹)

/-- Universal vanishing ideal of the image, after passing to the algebraic closure. -/
def monodromyIdeal {Γ I : Type} [Fintype I] [DecidableEq I] {l : ℕ} [Fact l.Prime]
    (M : Γ → Matrix I I ℤ_[l]) :
    Ideal (MvPolynomial (MatrixCoordinates I) (AlgebraicClosure ℚ_[l])) :=
  ⨅ σ : Γ, RingHom.ker (MvPolynomial.eval (matrixPoint (M σ)))

def HasConnectedMonodromy {K : Type} [Field K] (A : KGroup K) (g p : ℕ) : Prop :=
  ∀ (l : ℕ) [Fact l.Prime], l ≠ p →
    ∃ (basis : ℕ → Fin (2 * g) → Points A)
      (M : Galois K → Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ_[l]),
      RealizesTateAction A g l basis M ∧
      ConnectedSpace (PrimeSpectrum
        (MvPolynomial (MatrixCoordinates (Fin (2 * g))) (AlgebraicClosure ℚ_[l]) ⧸
          monodromyIdeal M))

def torsionPrimes {K : Type} [Field K] (A : KGroup K) (σ : Galois K) : Set ℕ :=
  {l | l.Prime ∧ ∃ x : Points A, x ≠ 1 ∧ x ^ l = 1 ∧ galoisAction σ x = x}

local instance (K : Type) [Field K] : MeasurableSpace (Galois K) := borel (Galois K)

/-- Theorem 1.2 on Geyer–Jarden in positive characteristic with connected monodromy. -/
theorem main :
    ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] [Algebra (ZMod p) K],
      (∃ S : Finset K, IntermediateField.adjoin (ZMod p) (S : Set K) = ⊤) →
      ∀ (A : KGroup K) (g : ℕ), 0 < g →
      topologicalKrullDim A.X.left = (g : WithBot ℕ∞) →
      Smooth A.X.hom → IsProper A.X.hom → GeometricallyConnected A.X.hom →
      HasTrivialEndomorphisms A → HasConnectedMonodromy A g p →
      ∀ (measure : Measure (Galois K)) [measure.IsHaarMeasure] [IsProbabilityMeasure measure],
        ∀ᵐ σ ∂measure, (torsionPrimes A σ).Infinite := by
  sorry

end

end OMA.S_arxiv_2611_34528
