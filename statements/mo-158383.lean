import Mathlib

/-!
# Trace theorem for `p = ∞`
https://mathoverflow.net/questions/158383

We use the Lipschitz-representative model of `W^{1,∞}` on a bounded Lipschitz
domain: `u` agrees almost everywhere in the domain with the restriction of a
Lipschitz function `v` (one can extend the representative to the plane). Its
trace is `v` on the frontier, measured with one-dimensional Hausdorff measure.
The sum norm uses the operator norm of the a.e. classical derivative of `v`,
which represents its weak derivative on the open domain. In this model the
estimate itself does not require any boundary regularity.
-/
namespace OMA.S_mo_158383
open Set MeasureTheory
open scoped NNReal
abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem main : ∀ (Ω : Set Plane), IsOpen Ω → Bornology.IsBounded Ω → IsConnected Ω →
    ∀ (u v : Plane → ℝ) (K : ℝ≥0), LipschitzWith K v → u =ᵐ[volume.restrict Ω] v →
    eLpNorm v ⊤ ((Measure.hausdorffMeasure 1).restrict (frontier Ω)) ≤
      eLpNorm u ⊤ (volume.restrict Ω) + eLpNorm (fderiv ℝ v) ⊤ (volume.restrict Ω) := by sorry
end OMA.S_mo_158383
