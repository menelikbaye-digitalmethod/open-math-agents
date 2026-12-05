import Mathlib

/-!
# Moments of a weighted sum of standard Brownian bridges

Source: https://mathoverflow.net/questions/272682
Credit: @marcusbuffett
-/

open MeasureTheory ProbabilityTheory Set

namespace OMA.S_mo_272682

/-- Each standard bridge has the centered Gaussian marginal with variance
`t * (1 - t)`. The sum has zero mean and its covariance includes all cross
terms. For independent bridges the cross terms vanish. -/
theorem main :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (B : Fin m → ℝ → Ω → ℝ) (w : Fin m → ℝ → ℝ)
    (hmeas : ∀ i t, Measurable (B i t))
    (hmarg : ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      P.map (B i t) = gaussianReal 0 (Real.toNNReal (t * (1 - t))))
    (s t : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1),
    (let X (r : ℝ) (ω : Ω) := ∑ i, w i r * B i r ω
     (∫ ω, X s ω ∂P) = 0 ∧
      covariance (X s) (X t) P =
        ∑ i, ∑ j, w i s * w j t * covariance (B i s) (B j t) P ∧
      (iIndepFun (fun i ω => (B i s ω, B i t ω)) P →
        (∀ i, covariance (B i s) (B i t) P = min s t - s * t) →
        covariance (X s) (X t) P = (min s t - s * t) * ∑ i, w i s * w i t)) := by
  sorry

end OMA.S_mo_272682
