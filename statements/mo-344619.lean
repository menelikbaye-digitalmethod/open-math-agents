import Mathlib

/-!
Source: https://mathoverflow.net/questions/344619
Credit: @joaonevess

The question asks for an argument for the following tail bound:
“Then with probability at least $1-\delta$,
$$\sup_{t\in T} Z_t \lesssim w(\Sigma^{1/2}T)
 + \log^{1/2}(1/\delta)\sup_{t\in T}\|Z_t\|_{L^2}.$$”
The stated assumption is that Z is centered and
$\mathbf{E}e^{\lambda\langle Z,z\rangle}\le e^{\lambda^2\|z\|_2^2/2}$
for every real lambda and every z.

Finite-dimensional real inner product spaces represent Euclidean
spaces in orthonormal coordinates. The other norm is an arbitrary
real seminorm with trivial kernel. The dual unit ball consists of t
whose absolute inner product with each point in the given norm's unit
ball is at most one. B is the positive square root of the covariance:
its positivity makes it self-adjoint and the bilinear identity
expresses $(B^2)_{ij}=\mathbf{E}(Z_i Z_j)$. Standard Gaussian measure is
$N(0,I)$ in the Euclidean structure. The L2 size is the square root of
the second moment, and delta is a confidence parameter in (0,1).
Integrability in the moment-generating-function bound gives its
ordinary finite expectation. The positive constant is universal.

The second answer distinguishes the displayed assumption from a
stronger sub-Gaussian increment hypothesis in the covariance metric.
The bound with the displayed assumption is refuted here by a centered
real variable equal to either sign with small equal probabilities and
zero otherwise.
-/

namespace OMA.S_mo_344619

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

noncomputable def dualBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (N : Seminorm ℝ E) : Set E :=
  {t | ∀ x, N x ≤ 1 → |⟪x, t⟫| ≤ 1}

noncomputable def supportValue {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Set E) (x : E) : ℝ :=
  sSup ((fun t => ⟪x, t⟫) '' T)

noncomputable def width {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] (B : E →L[ℝ] E) (T : Set E) : ℝ :=
  ∫ g, supportValue (B '' T) g ∂(stdGaussian E)

noncomputable def projectedL2 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (Z : Ω → E) (T : Set E) : ℝ :=
  sSup ((fun t => Real.sqrt (∫ ω, ⟪Z ω, t⟫ ^ 2 ∂μ)) '' T)

def IsCovarianceRoot {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (Z : Ω → E) (B : E →L[ℝ] E) : Prop :=
  B.IsPositive ∧
    ∀ x y, ⟪B x, B y⟫ = ∫ ω, ⟪Z ω, x⟫ * ⟪Z ω, y⟫ ∂μ

def MGFBound {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure Ω) (Z : Ω → E) : Prop :=
  ∀ (lam : ℝ) (z : E),
    Integrable (fun ω => Real.exp (lam * ⟪Z ω, z⟫)) μ ∧
    (∫ ω, Real.exp (lam * ⟪Z ω, z⟫) ∂μ) ≤ Real.exp (lam ^ 2 * ‖z‖ ^ 2 / 2)

def BoundWith (C : ℝ) : Prop :=
  ∀ (Ω E : Type) [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → E) (N : Seminorm ℝ E) (B : E →L[ℝ] E),
    (∀ x, N x = 0 → x = 0) → Measurable Z → Integrable Z μ →
    (∫ ω, Z ω ∂μ) = 0 →
    MGFBound μ Z → IsCovarianceRoot μ Z B →
    ∀ δ : ℝ, 0 < δ → δ < 1 →
      ENNReal.ofReal (1 - δ) ≤ μ {ω |
        supportValue (dualBall N) (Z ω) ≤ C *
          (width B (dualBall N) + Real.sqrt (Real.log (1 / δ)) *
            projectedL2 μ Z (dualBall N))}

theorem main : ∃ C : ℝ, 0 < C ∧ BoundWith C := by
  sorry

end OMA.S_mo_344619
