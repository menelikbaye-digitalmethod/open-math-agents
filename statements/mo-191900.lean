import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Convex.Function

/-!
# Angular logarithmic convexity of a heat kernel

MathOverflow 191900 asks whether the logarithm of the modulus of a heat kernel is
convex along each circle in the right half-plane. The real-time hypotheses are
expressed by the symmetric kernel semigroup law, its weak identity limit on
compactly supported continuous tests, and the Gaussian bound on Euclidean space.
-/

open Filter MeasureTheory Module Set
open scoped Topology

namespace OMA.S_mo_191900

/-- The kernel description of a symmetric heat semigroup with analytic time. -/
structure IsHeatKernel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (K : ℂ → E → E → ℂ) : Prop where
  measurable : ∀ z : ℂ, 0 < z.re → Measurable (fun p : E × E => K z p.1 p.2)
  hermitian : ∀ t : ℝ, 0 < t →
    ∀ᵐ p : E × E ∂(volume.prod volume), K t p.1 p.2 = star (K t p.2 p.1)
  gaussian : ∀ (t : ℝ), 0 < t → ∀ x y,
    ‖K t x y‖ ≤ t ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (4 * t))
  angularGaussian : ∀ (r θ : ℝ), 0 < r → θ ∈ Ioo (-Real.pi / 2) (Real.pi / 2) →
    ∀ x y, ‖K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) x y‖ ≤
      (r * Real.cos θ) ^ (-(finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x - y‖ ^ 2 * Real.cos θ / (2 * r))
  compose : ∀ s t : ℝ, 0 < s → 0 < t →
    ∀ᵐ p : E × E ∂(volume.prod volume),
      K (↑(s + t)) p.1 p.2 = ∫ u, K s p.1 u * K t u p.2
  weakIdentity : ∀ f g : E → ℂ, Continuous f → HasCompactSupport f →
    Continuous g → HasCompactSupport g →
    Tendsto (fun t : ℝ => ∫ x, star (g x) * (∫ y, K t x y * f y))
      (𝓝[>] 0) (𝓝 (∫ x, star (g x) * f x))
  holomorphic : ∀ x y, DifferentiableOn ℂ (fun z => K z x y) {z | 0 < z.re}

/-- For every radius and every pair of distinct spatial points, is the logarithm
of the modulus of the kernel convex as a function of the angle? -/
theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
      (K : ℂ → E → E → ℂ), IsHeatKernel K →
      ∀ (r : ℝ), 0 < r → ∀ x y, x ≠ y →
        ConvexOn ℝ (Ioo (-Real.pi / 2) (Real.pi / 2))
          (fun θ => Real.log ‖K ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) x y‖) := by
  sorry

end OMA.S_mo_191900
