import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-!
MathOverflow 215903. The angular and Schwinger normalizations are DLMF 10.32.1
and 10.32.10. Carlo Beenakker and Zorgoth noted the origin divergence in the
original discussion. See https://mathoverflow.net/questions/215903/.
-/

namespace OMA.S_mo_215903

/-- The order-zero modified Bessel function by the angular formula DLMF 10.32.1. -/
noncomputable def besselI (x : ℝ) : ℝ :=
  (∫ θ in (0:ℝ)..Real.pi, Real.cosh (x*Real.cos θ))/Real.pi

/-- The order-one modified Bessel function by the positive-real Schwinger formula DLMF 10.32.10. -/
noncomputable def besselK (x : ℝ) : ℝ :=
  x/4 * ∫ t in Ioi (0:ℝ), (t^2)⁻¹ * Real.exp (-t-x^2/(4*t))

noncomputable def original (a b c x : ℝ) : ℝ :=
  Real.cos (a*x)*besselI (b*x)*besselK (c*x)/x

noncomputable def finitePart (a b c : ℝ) : ℝ :=
  -(1/2) * ∫ θ in (0:ℝ)..Real.pi,
    (((1+((a/c:ℝ)+Complex.I*((b/c)*Real.cos θ:ℝ))^2):ℂ) ^ (1/2:ℂ)).re

/-- The absolutely convergent upper-half-line integral after a positive lower cutoff, when b<=c. -/
noncomputable def cutoff (a b c ε : ℝ) : ℝ := ∫ x in Ioi ε, original a b c x

/-- The upper improper-integral limit is tested from the fixed point 1. -/
noncomputable def upperPrimitive (a b c R : ℝ) : ℝ := ∫ x in (1:ℝ)..R, original a b c x

/-- Existence and evaluation of the finite part after subtracting the leading
origin divergence, together with the obstruction at infinity in the other parameter range. -/
theorem main : ∀ (a b c : ℝ), 0 < a → 0 < b → 0 < c →
    (b ≤ c →
      (∀ ε > 0, IntegrableOn (original a b c) (Ioi ε)) ∧
      Tendsto (fun ε => cutoff a b c ε - 1/(c*ε)) (𝓝[>] 0) (𝓝 (finitePart a b c)) ∧
      Tendsto (cutoff a b c) (𝓝[>] 0) atTop) ∧
    (c < b → ¬ ∃ L : ℝ, Tendsto (upperPrimitive a b c) atTop (𝓝 L)) := by
  sorry

end OMA.S_mo_215903
