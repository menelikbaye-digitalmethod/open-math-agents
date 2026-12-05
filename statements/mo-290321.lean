import Mathlib

/-! # Absolute continuity of DOS measure for Schrödinger operators
https://mathoverflow.net/questions/290321

Spectral-data formulation: `P` denotes the spectral projections of the operator
and `μ` its vector spectral measures. For a periodic operator the DOS is given
by the trace per fundamental cell. `loc` is multiplication by the indicator of
the cell. The trace is expanded in a Hilbert basis, using that for a projection
its quadratic form on `v` is the squared norm of its value on `v`.
-/
namespace OMA.S_mo_290321
open MeasureTheory
open scoped ENNReal
noncomputable section
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev H (n : ℕ) := Lp ℂ 2 (volume : Measure (Space n))

theorem main : ∀ (n : ℕ) (Q : Set (Space n)), MeasurableSet Q → volume Q ≠ 0 → volume Q ≠ ∞ →
  ∀ (P : Set ℝ → H n →L[ℂ] H n) (μ : H n → Measure ℝ),
  (∀ u B, MeasurableSet B → μ u B = ENNReal.ofReal (‖P B u‖ ^ 2)) →
  (∀ u, μ u ≪ volume) →
  ∀ (e : HilbertBasis ℕ ℂ (H n)) (loc : H n →L[ℂ] H n),
  (∀ u, ∀ᵐ x ∂volume, (loc u) x = Q.indicator (fun y => u y) x) →
  ∀ dos : Measure ℝ, (∀ B, MeasurableSet B → dos B =
    (∑' j : ℕ, ENNReal.ofReal (‖P B (loc (e j))‖ ^ 2)) / volume Q) → dos ≪ volume := by sorry
end
end OMA.S_mo_290321
