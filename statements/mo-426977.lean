import Mathlib
/-! # Norm of the Lipschitz-Killing differential forms
https://mathoverflow.net/questions/426977 -/
namespace OMA.S_mo_426977
open Finset
abbrev Label (m : ℕ) := Finset (Fin (m+1)) × Finset (Fin (m+1))
/-- Coefficients in the orthonormal coordinate wedges ordered by spatial index. Expansion along the last column omits i and gives sign (-1)^(m+i). -/
noncomputable def form (m k : ℕ) (n : EuclideanSpace ℝ (Fin (m+1))) (ω : ℝ) : EuclideanSpace ℝ (Label m) :=
  (((m+1-k : ℕ) : ℝ) * ω)⁻¹ • ∑ i : Fin (m+1), ∑ s ∈ ((univ.erase i).powersetCard k), EuclideanSpace.single (s, (univ.erase i) \ s) ((-1 : ℝ)^(m+i.val) * n i)
theorem main : ∀ (m k : ℕ) (_ : k ≤ m) (n : EuclideanSpace ℝ (Fin (m+1))),
  let ω := (MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin (m+1-k))) 1)).toReal
  ‖form m k n ω‖ = Real.sqrt (m.choose k) * ‖n‖ / ((m+1-k : ℕ) * ω) := by sorry
end OMA.S_mo_426977
