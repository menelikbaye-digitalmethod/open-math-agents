import Mathlib

/-!
# Concentration of measure for gaussian inner products

Source: https://mathoverflow.net/questions/9551 (anadim, 2009-12-22).

The question asks whether concentration results hold for the inner product of two independent
length-`n` standard Gaussian vectors `X, Y`, in particular whether the tail probability
`Pr(|⟨X, Y⟩| ≥ t)` decays exponentially for meaningful thresholds `t`.

This formalization states the standard Bernstein-type sub-exponential tail bound for
`S = ∑ i : Fin n, X i * Y i` when `n ≥ 1` and all `2 * n` coordinates of `X` and `Y` are
independent standard real Gaussians `gaussianReal 0 1`: for every `t ≥ 0`,
`P(|S| ≥ t) ≤ 2 * exp (-min (t^2 / (4 * n)) (t / (2 * √2)))`.
-/

namespace OMA.S_mo_9551

open MeasureTheory ProbabilityTheory

/-- Sub-exponential concentration inequality for the inner product of two independent standard
Gaussian vectors `X, Y : Fin n → Ω → ℝ` with `n ≥ 1`. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X Y : Fin n → Ω → ℝ),
      (∀ i, Measurable (X i)) →
      (∀ i, Measurable (Y i)) →
      iIndepFun (Sum.elim X Y) P →
      (∀ i, P.map (X i) = gaussianReal 0 1) →
      (∀ i, P.map (Y i) = gaussianReal 0 1) →
      ∀ t : ℝ, 0 ≤ t →
        (P {ω | t ≤ |∑ i : Fin n, X i ω * Y i ω|}).toReal ≤
          2 * Real.exp (-min (t ^ 2 / (4 * (n : ℝ))) (t / (2 * Real.sqrt 2))) := by
  sorry

end OMA.S_mo_9551
