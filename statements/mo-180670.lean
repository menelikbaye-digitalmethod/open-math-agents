import Mathlib

namespace OMA.S_mo_180670

open TopologicalSpace

/-- MO 180670: Does every compact, Hausdorff, non-metrizable space contain a closed,
non-metrizable, totally disconnected subspace? -/
theorem main :
    ∀ (K : Type) [TopologicalSpace K],
      CompactSpace K → T2Space K → ¬ MetrizableSpace K →
      ∃ L : Set K, IsClosed L ∧ ¬ MetrizableSpace L ∧ IsTotallyDisconnected L := by
  sorry

end OMA.S_mo_180670
