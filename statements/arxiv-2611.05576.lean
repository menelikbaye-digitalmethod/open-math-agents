import Mathlib

/-!
# Admissibility interval for the OSWR critical point

Alejandro Alfonso Rodriguez, Martin J. Gander, and Felix Kwok,
*A First Closed-Form Robin Parameter for Optimized Schwarz Waveform Relaxation
as a Function of Iteration Count, Overlap, and Time Window Length*,
Section 3.2, the solution set of (3.6) with endpoints (3.7) and threshold (3.9).
https://arxiv.org/abs/2611.05576

The upper critical point is admissible when its defining discriminant is
nonnegative and the square-root inequality (3.6) holds. The interval
changes at the threshold √5 because the right-hand side can be negative.
-/

namespace OMA.S_arxiv_2611_05576

theorem main : ∀ (p r : ℝ), 0 < p → 0 ≤ r →
    let A := 4 * p + 2 * p ^ 2
    let B := p ^ 4 + 2 * p ^ 3 - p ^ 2
    let Δ := A ^ 2 / 4 + A * p - B
    let lower := p + A / 2 - Real.sqrt Δ
    let upper := p + A / 2 + Real.sqrt Δ
    (0 ≤ A * r - B ∧ r - p ≤ Real.sqrt (A * r - B)) ↔
      if p < Real.sqrt 5 then B / A ≤ r ∧ r ≤ upper
      else lower ≤ r ∧ r ≤ upper := by
  sorry

end OMA.S_arxiv_2611_05576
