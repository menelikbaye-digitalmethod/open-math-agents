import Mathlib

namespace OMA.S_mo_304566

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators NNReal ENNReal Topology

/-- Dyadic grid points clipped to the interval of integration. -/
noncomputable def gridPoint (n k : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  min t ((k : ℝ≥0) / (2 : ℝ≥0) ^ n)

/-- Left-endpoint sums with integrand given by the real sign of the starting value. -/
noncomputable def signItoSum {Ω : Type*} (W : ℝ≥0 → Ω → ℝ)
    (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ k ∈ Finset.range (Nat.ceil ((2 : ℝ≥0) ^ n * t)),
    Real.sign (W (gridPoint n k t) ω) *
      (W (gridPoint n (k + 1) t) ω - W (gridPoint n k t) ω)

/-- At every time, the integral is the mean-square limit of the adapted step sums. -/
def IsSignItoIntegral {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (W X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, Tendsto (fun n : ℕ ↦ eLpNorm (fun ω ↦ signItoSum W n t ω - X t ω) 2 P)
    atTop (𝓝 0)

/--
Wai asks on MathOverflow whether the process obtained by integrating the sign of a
real Brownian motion against that same Brownian motion is itself Brownian motion.
Source: https://mathoverflow.net/questions/304566
Credit: @evnsnclr

The opening sentence takes the integral from 0 to t, with t ranging over all
nonnegative times as in the answer. The question calls W a Brownian motion, so
we use its standard real law starting at zero on a probability space, with
almost surely continuous paths. The same Brownian-motion convention applies to
the integral process on the same probability space. Wai explicitly takes
sign at zero to be zero in a comment on the answer. The Itô integral in the
opening sentence is represented by its continuous version via the L² limit
at each t of left-endpoint dyadic sums, with the final interval clipped at t.

Not stated here: The request for intuition about positivity is explanatory.

Exact rational checks compared the clipped grid and signed increments with hand
calculations. At t = 0 the sum is empty. At t = 3/4, mesh 1/2, and sample values
0, 2, 1, the endpoints are 0, 1/2, 3/4 and the terms are 0, -1.
At t = 1, mesh 1/4, and sample values 0, 2, 0, -1, -3, the terms are 0, -2, 0, 2.
-/
theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (W : ℝ≥0 → Ω → ℝ), IsBrownianReal W P →
      ∃ X : ℝ≥0 → Ω → ℝ, IsSignItoIntegral P W X ∧ IsBrownianReal X P := by
  sorry

end OMA.S_mo_304566
