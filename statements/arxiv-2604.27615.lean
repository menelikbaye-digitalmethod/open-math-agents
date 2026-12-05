import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.IsClosedRestrict

open Set Metric

namespace OMA.S_arxiv_2604_27615

-- Lemma 4.11: Hausdorff openness of uniform Reeb disjointness.
theorem main : ∀ {Y : Type*} [MetricSpace Y] (J : Set ℝ) (A B : Set Y)
    (flow : ℝ × Y → Y) (hflow : Continuous flow)
    (hJ : IsCompact J) (hA : IsCompact A) (hB : IsCompact B)
    (h : ∀ t ∈ J, Disjoint ((fun y => flow (t, y)) '' A) B),
    ∃ δ > 0, ∀ A' : Set Y, IsCompact A' →
      hausdorffEDist A' A < ENNReal.ofReal δ →
      ∀ t ∈ J, Disjoint ((fun y => flow (t, y)) '' A') B := by
  sorry

end OMA.S_arxiv_2604_27615
