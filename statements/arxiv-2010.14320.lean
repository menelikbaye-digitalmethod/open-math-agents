import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Limiting zero law under repeated differentiation

Source: https://arxiv.org/abs/2010.14320, Hoskins and Kabluchko, §1.1, (1).
This is the existence of a deterministic weak limit for an arbitrary common
law on ℂ. It does not assert the specialized formulas for symmetric laws.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2010_14320

open Filter MeasureTheory Polynomial
open scoped BigOperators Topology ENNReal BoundedContinuousFunction

noncomputable section

/-- The test integral against the zero counting measure, with each zero
counted with multiplicity and with mass 1/n. -/
def rootStatistic (n : ℕ) (t : ℝ) (z : ℕ → ℂ) (f : ℂ →ᵇ ℝ) : ℝ :=
  let p : Polynomial ℂ := ∏ i ∈ Finset.range n, (X - C (z i))
  let q := (Polynomial.derivative^[⌊t * (n : ℝ)⌋₊]) p
  ((q.roots.map fun w => f w).sum) / (n : ℝ)

/-- The product law of the i.i.d. roots is canonical. Testing each bounded
continuous function in probability expresses weak convergence in probability
to the deterministic measure. -/
theorem main :
    ∀ (μ₀ : Measure ℂ) [IsProbabilityMeasure μ₀] (t : ℝ), 0 ≤ t → t < 1 →
      ∃ μt : Measure ℂ, μt Set.univ = ENNReal.ofReal (1 - t) ∧
        ∀ (f : ℂ →ᵇ ℝ) (ε : ℝ), 0 < ε →
          Tendsto (fun n : ℕ =>
            (Measure.infinitePi (fun _ : ℕ => μ₀))
              {z | ε ≤ |rootStatistic n t z f - ∫ w, f w ∂μt|})
            atTop (𝓝 0) := by
  sorry

end

end OMA.S_arxiv_2010_14320
