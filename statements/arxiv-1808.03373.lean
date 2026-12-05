import Mathlib

/-!
# Lane pressure in the one-step quadratic queue drift

David Rey and Michael W. Levin, *Blue Phase: Optimal Network Traffic Control
for Legacy and Autonomous Vehicles*, Section 4, pointwise drift decomposition
in the proof of Theorem 1 immediately before equation (25).
https://arxiv.org/abs/1808.03373

For a realized step of the queue update (1), the quadratic change is the
squared queue increment plus twice its inner product with the old queue.
On the active source and internal lanes, that inner product is the
exogenous source term minus departures weighted by downstream-adjusted
lane pressure. Routing to sinks is outside the active queue sums.
-/

namespace OMA.S_arxiv_1808_03373

theorem main : ∀ {ι : Type*} (active source internal : Finset ι)
    (x xNext service arrivals : ι → ℝ) (turn : ι → ι → ℝ),
    source ⊆ active → internal ⊆ active →
    (∀ j ∉ source, arrivals j = 0) →
    (∀ i j, j ∈ active → j ∉ internal → turn i j = 0) →
    (∀ j ∈ active,
      xNext j = x j - service j + (∑ i ∈ active, turn i j * service i) + arrivals j) →
    (∑ j ∈ active, (xNext j)^2) - (∑ j ∈ active, (x j)^2) =
      (∑ j ∈ active, (xNext j - x j)^2) +
        2 * ((∑ i ∈ active, service i * (-(x i) + ∑ j ∈ internal, x j * turn i j))
          + ∑ j ∈ source, x j * arrivals j) := by
  sorry

end OMA.S_arxiv_1808_03373
