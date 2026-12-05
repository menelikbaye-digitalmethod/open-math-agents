import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Berry–Esseen bound for operator norm of matrix averages

Source: https://mathoverflow.net/questions/344527

A real square matrix is represented by its entries in a Euclidean space, so the Euclidean norm
on that space is the Frobenius norm. `operatorNorm` is the matrix norm induced by
the Euclidean norm on column vectors. For an independent sample with mean the
identity, `normalizedSummand` multiplies each centered matrix by a positive
scalar `s`. Their sum is `s * n` times the centered average.

For finite third moments, the comparison law is the centered Gaussian with
covariance equal to the sum of the normalized summands' covariance matrices. The bound is a quantitative
smoothing inequality. Its right side combines a Gaussian shell probability
and a term proportional to the sum of the Frobenius third moments of the
normalized summands and their Gaussian counterparts. The smoothing kernel is
any nonnegative Schwartz function of integral one supported in the prescribed
operator-norm ball. If a third moment is infinite, the bound is one. Singular
covariances and independent samples with unequal distributions are allowed.
-/

namespace OMA.S_mo_344527

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace FourierTransform SchwartzMap

abbrev Entries (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

noncomputable def identityEntries (d : ℕ) : Entries d :=
  WithLp.toLp 2 fun ij ↦ (1 : Matrix (Fin d) (Fin d) ℝ) ij.1 ij.2

noncomputable def operatorNorm {d : ℕ} (x : Entries d) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.of fun i j ↦ x (i, j))‖

noncomputable def normalizedSummand {d n : ℕ} {Ω : Type*}
    (A : Fin n → Ω → Entries d) (s : ℝ) (i : Fin n) (ω : Ω) : Entries d :=
  s • (A i ω - identityEntries d)

noncomputable def covarianceMatrix {d : ℕ} (μ : Measure (Entries d)) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℝ :=
  (covarianceBilin μ).toBilinForm.toMatrix
    (EuclideanSpace.basisFun (Fin d × Fin d) ℝ).toBasis

noncomputable def comparison {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n → Ω → Entries d) : Measure (Entries d) :=
  multivariateGaussian 0 (∑ i, covarianceMatrix (P.map (X i)))

noncomputable def thirdMoment {d : ℕ} (μ : Measure (Entries d)) : ℝ :=
  ∫ x, ‖x‖ ^ 3 ∂μ

noncomputable def momentSum {d n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Fin n → Ω → Entries d) : ℝ :=
  ∑ i, (thirdMoment (P.map (X i)) +
    thirdMoment (multivariateGaussian 0 (covarianceMatrix (P.map (X i)))))

noncomputable def smoothingFactor {d : ℕ} (φ : 𝓢(Entries d, ℂ)) : ℝ :=
  4 * (2 * Real.pi) ^ 3 * ∫ u, ‖u‖ ^ 3 * ‖(𝓕 φ) u‖

def normBall {d : ℕ} (t : ℝ) : Set (Entries d) := {x | operatorNorm x ≤ t}

open Classical in
/-- A Berry–Esseen smoothing bound at every threshold for the matrix operator norm. -/
theorem main :
    ∀ (d n : ℕ), 0 < n → ∀ {Ω : Type*} [MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P] (A : Fin n → Ω → Entries d),
      iIndepFun A P → (∀ i, Integrable (A i) P) →
      (∀ i, (∫ ω, A i ω ∂P) = identityEntries d) →
      ∀ (s : ℝ), 0 < s → ∀ (t ε : ℝ), 0 < ε →
      ∀ (φ : 𝓢(Entries d, ℂ)),
      (∀ x, 0 ≤ (φ x).re) → (∫ x, (φ x).re) = 1 →
      (∀ x, ε < operatorNorm x → (φ x).re = 0) →
      let X := normalizedSummand A s
      let G := comparison P X
      |P.real {ω | operatorNorm (∑ i, X i ω) ≤ t} - G.real (normBall t)| ≤
        if ∀ i, MemLp (X i) 3 P then
          G.real (normBall (t + 2 * ε) \ normBall (t - 2 * ε)) +
            (volume : Measure (Entries d)).real (normBall (t + ε)) *
              smoothingFactor φ * momentSum P X
        else 1 := by sorry

end OMA.S_mo_344527
