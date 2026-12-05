import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Express Dirichlet energy $E_\mu(f) := \int \|\nabla f(x)\|^2\,d\mu(x)$ in terms of Fourier information alone

Source: https://mathoverflow.net/questions/396149

For every dimension, every real $C^1$ function, and every Borel probability measure,
the energy is the integral of the sum of squares of limits of Fourier pairings. The
limits test the Fourier transform of the function against inverse transforms of
directional derivatives of translated, shrinking, integral-one smooth bumps.
The measure enters through its characteristic function in an explicit frequency integral.
Continuous cutoffs and smooth convolution allow this integral to recover the full energy.
The nonnegative integral takes values in `ℝ≥0∞` and permits infinite energy.
The measure can be the standard Gaussian or normalized surface measure on the unit
sphere, since the formula applies to singular measures as well as measures with density.

A $C^1$ function can grow too fast to be a tempered distribution. Its Fourier
transform is therefore interpreted by transposition on Schwartz tests whose
forward Fourier transforms have compact support. When the function is integrable
this agrees with pairing its ordinary Fourier transform with those tests.
-/

open MeasureTheory Filter
open scoped Convolution ENNReal FourierTransform SchwartzMap Topology

namespace OMA.S_mo_396149

noncomputable section

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Frequency-space test functions on which the transform of any locally integrable
function can be evaluated. -/
abbrev FourierTest (d : ℕ) :=
  {φ : 𝓢(Space d, ℂ) // HasCompactSupport ((𝓕 φ : 𝓢(Space d, ℂ)) : Space d → ℂ)}

/-- The Fourier transform by transposition, with a bilinear pairing. -/
def fourierDistribution {d : ℕ} (f : Space d → ℝ) (φ : FourierTest d) : ℂ :=
  ∫ y, (f y : ℂ) * (𝓕 φ.val : 𝓢(Space d, ℂ)) y

/-- A smooth bump centered at `x`, with outer radius `1 / (n + 1)`. -/
def bump {d : ℕ} (x : Space d) (n : ℕ) : ContDiffBump x where
  rIn := 1 / ((n : ℝ) + 1) / 2
  rOut := 1 / ((n : ℝ) + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := half_lt_self (by positivity)

/-- The integral-one bump used in the Fourier probes. -/
def mollifier {d : ℕ} (x : Space d) (n : ℕ) : Space d → ℝ :=
  (bump x n).normed volume

/-- The directional derivative of the mollifier, considered as a complex Schwartz function. -/
def derivativeTest {d : ℕ} (x v : Space d) (n : ℕ) : 𝓢(Space d, ℂ) := by
  have h := (bump x n).hasCompactSupport_normed (μ := volume)
  apply (HasCompactSupport.comp_left (h.fderiv_apply ℝ v) Complex.ofReal_zero).toSchwartzMap
  exact Complex.ofRealCLM.contDiff.comp
    (((bump x n).contDiff_normed (μ := volume) (n := ⊤)).fderiv_right (by simp) |>.clm_apply
      contDiff_const)

/-- The probe whose forward transform is the directional derivative of the bump. -/
def frequencyProbe {d : ℕ} (x v : Space d) (n : ℕ) : FourierTest d :=
  ⟨𝓕⁻ (derivativeTest x v n), by
    rw [FourierTransform.fourier_fourierInv_eq]
    change HasCompactSupport (fun y : Space d => ((fderiv ℝ (mollifier x n) y v : ℝ) : ℂ))
    exact HasCompactSupport.comp_left (g := Complex.ofReal)
      ((bump x n).hasCompactSupport_normed (μ := volume) |>.fderiv_apply ℝ v)
      Complex.ofReal_zero⟩

/-- A directional derivative recovered from the frequency data. -/
def recoveredDerivative {d : ℕ} (F : FourierTest d → ℂ) (x v : Space d) : ℝ :=
  limUnder atTop fun n => -(F (frequencyProbe x v n)).re

/-- Smooth a continuous compactly supported weight before Fourier transforming it. -/
def smoothWeight {d : ℕ} (g : Space d → ℝ) (n : ℕ) : Space d → ℝ :=
  mollifier 0 n ⋆[ContinuousLinearMap.lsmul ℝ ℝ] g

/-- The real part of the Fourier pairing of a smoothed weight and a characteristic function. -/
def spectralIntegral {d : ℕ} (χ : Space d → ℂ) (g : Space d → ℝ) (n : ℕ) : ℝ :=
  (∫ ξ, 𝓕 (fun x => (smoothWeight g n x : ℂ)) ξ * χ ((2 * Real.pi) • ξ)).re

/-- A compactly supported cutoff that increases to one as its radius grows. -/
def energyCutoff {d : ℕ} (R : ℕ) (x : Space d) : ℝ :=
  max 0 (min 1 ((R : ℝ) + 1 - ‖x‖))

/-- The energy as a function of the two Fourier data sets. -/
def spectralEnergy {d : ℕ} (F : FourierTest d → ℂ) (χ : Space d → ℂ) : ℝ≥0∞ :=
  ⨆ R : ℕ, ENNReal.ofReal (limUnder atTop (spectralIntegral χ (fun x =>
    energyCutoff R x * ∑ j : Fin d,
      recoveredDerivative F x (EuclideanSpace.basisFun (Fin d) ℝ j) ^ 2)))

theorem main : ∀ (d : ℕ) (μ : Measure (Space d)) [IsProbabilityMeasure μ]
    (f : Space d → ℝ), ContDiff ℝ 1 f →
    (∫⁻ x, ENNReal.ofReal (‖gradient f x‖ ^ 2) ∂μ) =
      spectralEnergy (fourierDistribution f) (charFun μ) := by sorry

end

end OMA.S_mo_396149
