import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Data.ENNReal.Holder

/-!
# A global restriction estimate from local estimate
Source: https://mathoverflow.net/questions/243359

A nonzero finite-dimensional real inner product space represents Euclidean space in
any positive dimension, with its canonical Lebesgue measure. A smooth hypersurface
is locally the zero set of a smooth real-valued function with nonzero derivative.
The neighborhood is the open metric neighborhood, measured by restricted Lebesgue
measure. The exponents are extended nonnegative reals, so the two endpoints and
the convention (1/\infty = 0) are included.

The hypothesis is estimate (1) for smooth compactly supported functions in every
ball. The conclusion is a bounded Fourier restriction operator on all of (L^p),
agreeing almost everywhere with the Fourier integral on (L^1 \cap L^p).
Each constant is uniform in the center, radius, and function. The proposed summation
estimate (3) is the suggested route to the implication under the given condition
(q \le p,p').
-/

open MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform

namespace OMA.S_mo_243359

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def SmoothHypersurface (S : Set E) : Prop :=
  ∀ x ∈ S, ∃ (U : Set E) (φ : E → ℝ),
    IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ φ U ∧
      (∀ y ∈ U, y ∈ S ↔ φ y = 0) ∧ fderivWithin ℝ φ U x ≠ 0

def neighborhood (S : Set E) (r : ℝ) : Set E :=
  ⋃ x ∈ S, Metric.ball x r

noncomputable def scale (C α R : ℝ) (q : ℝ≥0∞) : ℝ≥0∞ :=
  ENNReal.ofReal (C * R ^ (α - (q⁻¹).toReal))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def LocalEstimate (S : Set E) (p q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → ∀ (x : E) (f : E → ℂ),
    ContDiff ℝ ∞ f → tsupport f ⊆ Metric.ball x R →
      eLpNorm (𝓕 f) q (volume.restrict (neighborhood S R⁻¹)) ≤
        scale C α R q * eLpNorm f p (volume.restrict (Metric.ball x R))

def GlobalEstimate (S : Set E) (p q : ℝ≥0∞) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R →
    let μ := volume.restrict (neighborhood S R⁻¹)
    ∃ T : Lp ℂ p (volume : Measure E) →ₗ[ℂ] Lp ℂ q μ,
      (∀ g, eLpNorm (T g) q μ ≤ scale C α R q * eLpNorm g p volume) ∧
        ∀ (f : E → ℂ) (hf : MemLp f p volume), Integrable f volume →
          (T (hf.toLp f) : E → ℂ) =ᵐ[μ] 𝓕 f

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
      (S : Set E), SmoothHypersurface S →
      ∀ (p q p' : ℝ≥0∞) (α : ℝ),
        1 ≤ p → 1 ≤ q → ENNReal.HolderConjugate p p' → q ≤ p → q ≤ p' → 0 ≤ α →
        LocalEstimate S p q α → GlobalEstimate S p q α := by sorry

end OMA.S_mo_243359
