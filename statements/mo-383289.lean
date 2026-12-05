import Mathlib
/-! # Random sets of points and hyperplanes in high dimensions
https://mathoverflow.net/questions/383289

A nonasymptotic necessary lower bound, valid along any sequence n=n(d), p=p(n).
For instance take t=1-2p when p is small. Uniform b has |b| uniform on [0,1].
The bound only requires the uniform marginals of the joint experiment.
-/
namespace OMA.S_mo_383289
open Set MeasureTheory Metric
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)
theorem main : ∀ {d n : ℕ} [NeZero d] [NeZero n] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Fin n → Ω → E d) (b : Ω → ℝ),
    (∀ i (s : Set (E d)), MeasurableSet s → μ.real (X i ⁻¹' s) = volume.real (s ∩ closedBall 0 1) / volume.real (closedBall (0 : E d) 1)) →
    (∀ t ∈ Icc (0:ℝ) 1, μ.real {w | t < |b w|} = 1-t) →
    ∀ p ∈ Ico (0:ℝ) 1,
    μ.real {w | Disjoint (convexHull ℝ (range (fun i => X i w))) {z | z (0 : Fin d) = b w}} ≤ p →
    ∀ t ∈ Ioo (0:ℝ) (1-p), (1-t-p) / (2 * Real.sqrt (1-t^2)^d) ≤ n := by sorry
end OMA.S_mo_383289
