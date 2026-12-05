import Mathlib

/-!
# Global minima of real Fourier transforms of symmetric probability measures

Source: https://mathoverflow.net/questions/135927
Credit: @Katsurado

The question asks for a method that finds a global minimizer under the stated
hypotheses. This is the underlying universal attainment assertion. The source
specifies no model of computation. The measure is symmetric and concentrated on
the body; it need not be normalized volume. Reflection symmetry makes the sine
integral vanish, so the real transform is the integral of the cosine.
-/

namespace OMA.S_mo_135927

open MeasureTheory
open scoped Topology

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def transform {d : ℕ} (μ : Measure (Space d)) (ξ : Space d) : ℝ :=
  ∫ x, Real.cos (2 * Real.pi * inner ℝ ξ x) ∂μ

theorem main : ∀ (d : ℕ) (P : Set (Space d))
    (hcompact : IsCompact P) (hconvex : Convex ℝ P)
    (hinterior : (interior P).Nonempty) (hsymm : ∀ x, x ∈ P ↔ -x ∈ P)
    (μ : Measure (Space d)) [IsProbabilityMeasure μ] (hsupport : μ Pᶜ = 0)
    (hreflect : Measure.map (fun x : Space d => -x) μ = μ),
    ∃ ξ : Space d, ∀ η : Space d, transform μ ξ ≤ transform μ η := by
  sorry

end OMA.S_mo_135927
