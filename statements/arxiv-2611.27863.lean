import Mathlib

namespace OMA.S_arxiv_2611_27863

open MeasureTheory
open scoped BigOperators

noncomputable section

abbrev Sites (n : ℕ) := Fin n → ℝ
abbrev RealMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev ComplexMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

open Classical in
/-- The scaled graph Laplacian with the energy subtracted. -/
def energyMatrix {n : ℕ} (G : SimpleGraph (Fin n)) (E disorder : ℝ) : ComplexMatrix n :=
  ((disorder : ℂ)⁻¹) • (G.lapMatrix ℂ - (E : ℂ) • (1 : ComplexMatrix n))

def conductance {n : ℕ} (H : ComplexMatrix n) (ε : ℝ) : RealMatrix n :=
  let A := H + (((1 + ε) / Real.sqrt 2 : ℝ) : ℂ) • Complex.I • (1 : ComplexMatrix n)
  fun i j => ‖A⁻¹ i j‖ ^ 2

def pinning {n : ℕ} (W : RealMatrix n) (ε : ℝ) : Sites n :=
  fun i => ε * ∑ j, W i j

def andersonMoment {n : ℕ} (H : ComplexMatrix n) (ε p : ℝ) (o : Fin n) : ℝ :=
  let μ := ProbabilityTheory.cauchyMeasure 0 (Real.toNNReal (1 / Real.sqrt 2))
  ∫ v : Sites n,
    let A := H + Matrix.diagonal (fun i => (v i : ℂ)) +
      (((ε / Real.sqrt 2 : ℝ) : ℂ) * Complex.I) • (1 : ComplexMatrix n)
    |Real.sqrt 2 * (A⁻¹ o o).im| ^ p ∂(Measure.pi (fun _ : Fin n => μ))

def betaMatrix {n : ℕ} (W : RealMatrix n) (r : ℝ) (β : Sites n) : RealMatrix n :=
  Matrix.diagonal β - r • W

/-- Density on the positive-definite cone, up to its constant of normalization. -/
def betaWeight {n : ℕ} (A : RealMatrix n) (b : Sites n) : ℝ :=
  Real.exp (-(∑ i, ∑ j, A i j) / 2 -
    (∑ i, b i * (A⁻¹.mulVec b) i) / 2 + ∑ i, b i) / Real.sqrt A.det

def sigmaMoment {n : ℕ} (W : RealMatrix n) (η : Sites n) (r p : ℝ) (o : Fin n) : ℝ :=
  let cone := {β : Sites n | (betaMatrix W r β).PosDef}
  let b : Sites n := fun i => r * η i
  let density := fun β : Sites n => betaWeight (betaMatrix W r β) b
  (∫ β in cone,
    let ψ := (betaMatrix W r β)⁻¹.mulVec b
    (η o + (W.mulVec ψ) o) ^ p * density β) / (∫ β in cone, density β)

def onePointTarget (p : ℝ) : ℝ :=
  p - Real.Gamma (p + 1 / 2) / (Real.sqrt Real.pi * Real.Gamma p)

def onePointIntegral (p r : ℝ) : ℝ :=
  Real.sqrt r / (2 * Real.sqrt Real.pi) *
    ∫ u in Set.Ioi (0 : ℝ), Real.exp (-r * u) * u ^ (-(3 / 2 : ℝ)) * ((1 + u) ^ p - 1)

/-- The two-sided comparison from Conjecture 1 with the explicit
lower constant from Conjecture 2 and equation (5.1). -/
theorem main :
    ∀ p : ℝ, 0 < p → p ≤ 1 / 2 →
      ∃ r : ℝ, 0 < r ∧ r < 1 ∧ onePointIntegral p r = onePointTarget p ∧
        ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
          G.Connected →
          (∀ i j : Fin n, ∃ e : G ≃g G, e i = j) →
          ∀ (E disorder ε : ℝ), 0 < disorder → 0 < ε → ∀ o : Fin n,
            let H := energyMatrix G E disorder
            let W := conductance H ε
            let η := pinning W ε
            sigmaMoment W η r p o ≤ andersonMoment H ε p o ∧
              andersonMoment H ε p o ≤ sigmaMoment W η 1 p o := by
  sorry

end

end OMA.S_arxiv_2611_27863
