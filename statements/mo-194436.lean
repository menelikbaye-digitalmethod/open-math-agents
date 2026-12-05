import Mathlib

/-! # Probabilities involving Beurling density
https://mathoverflow.net/questions/194436 -/
namespace OMA.S_mo_194436
open Filter MeasureTheory
open scoped Classical
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
noncomputable def count {d : ℕ} (A : Finset (Space d)) (r : ℝ) (x : Space d) : ℕ := by
  classical
  exact (A.filter (fun y => y ∈ Metric.ball x r)).card
noncomputable def densities {d : ℕ} (A : Finset (Space d)) : ℝ × ℝ :=
  (limsup (fun r : ℝ => (sSup (Set.range (count A r)) : ℕ) / (r ^ d : ℝ)) atTop,
   liminf (fun r : ℝ => (sInf (Set.range (count A r)) : ℕ) / (r ^ d : ℝ)) atTop)
/-- The joint law of the upper and lower densities is concentrated at (0,0), for any finite sample size and sampling law. -/
theorem main : ∀ (d n : ℕ), d ≠ 0 → ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Fin n → Space d) (E : Set (ℝ × ℝ)), μ {ω | densities (Finset.univ.image (X ω)) ∈ E} = (if (0,0) ∈ E then 1 else 0) := by sorry
end OMA.S_mo_194436
