import Mathlib

/-!
# Inner products of real Gaussian processes

Source: https://mathoverflow.net/questions/288206
Credit: @romechenko

Coordinates in a countable orthonormal basis represent the square
integrable sample paths. For a jointly Gaussian pair, the mean and
the entire block covariance determine each finite projected law.
The characteristic functions of these products converge to that of
the Hilbert-space inner product. For centered independent pairs the
finite characteristic function has a determinant formula.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

namespace OMA.S_mo_288206

abbrev Block (n : ℕ) := Fin n ⊕ Fin n

def jointCoordinates {Ω : Type*} (X Y : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    EuclideanSpace ℝ (Block n) :=
  WithLp.toLp 2 (Sum.elim (fun i => X i.val ω) (fun i => Y i.val ω))

noncomputable def pairedSum {n : ℕ} (z : EuclideanSpace ℝ (Block n)) : ℝ :=
  ∑ i : Fin n, z (Sum.inl i) * z (Sum.inr i)

noncomputable def meanVector {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (Z : Ω → EuclideanSpace ℝ (Block n)) :
    EuclideanSpace ℝ (Block n) :=
  WithLp.toLp 2 fun i => ∫ ω, Z ω i ∂μ

noncomputable def covMatrix {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {n : ℕ} (Z : Ω → EuclideanSpace ℝ (Block n)) :
    Matrix (Block n) (Block n) ℝ :=
  fun i j => covariance (fun ω => Z ω i) (fun ω => Z ω j) μ

noncomputable def productPhase (t z : ℝ) : ℂ :=
  Complex.exp ((t * z : ℝ) * Complex.I)

noncomputable def centeredIndependentCF {n : ℕ} (t : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) : ℂ :=
  (Real.sqrt (Matrix.det (1 + t ^ 2 • (A * B))) : ℂ)⁻¹

noncomputable def standardPair : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

noncomputable def signedCopy (w : ℝ × ℝ) : ℝ := if 0 ≤ w.2 then w.1 else -w.1

theorem main :
    (∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X Y : ℕ → Ω → ℝ),
      (∀ i, Measurable (X i) ∧ Measurable (Y i)) →
      (∀ᵐ ω ∂μ, Summable (fun i => (X i ω) ^ 2) ∧ Summable (fun i => (Y i ω) ^ 2)) →
      (∀ n, IsGaussian (μ.map (jointCoordinates X Y n))) →
      let G := fun n =>
        multivariateGaussian (meanVector μ (jointCoordinates X Y n))
          (covMatrix μ (jointCoordinates X Y n))
      (∀ n, (μ.map (fun ω => pairedSum (jointCoordinates X Y n ω))) =
        (G n).map pairedSum) ∧
      ∀ t : ℝ, Tendsto (fun n => ∫ z, productPhase t (pairedSum z) ∂(G n)) atTop
        (𝓝 (∫ ω, productPhase t (∑' i, X i ω * Y i ω) ∂μ))) ∧
    (∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
      A.PosSemidef → B.PosSemidef → ∀ t : ℝ,
      (∫ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        productPhase t (∑ i, z.1 i * z.2 i)
        ∂((multivariateGaussian 0 A).prod (multivariateGaussian 0 B))) =
        centeredIndependentCF t A B) ∧
    (standardPair.map signedCopy = gaussianReal 0 1 ∧
      covariance Prod.fst signedCopy standardPair = 0 ∧
      covariance Prod.fst Prod.snd standardPair = 0 ∧
      (∫ w, (w.1 * signedCopy w) ^ 2 ∂standardPair) = 3 ∧
      (∫ w, (w.1 * w.2) ^ 2 ∂standardPair) = 1) := by
  sorry

end OMA.S_mo_288206
