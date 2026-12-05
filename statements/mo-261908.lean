import Mathlib

open CategoryTheory Simplicial

namespace OMA.S_mo_261908

theorem main :
    ∃ K : SSet.{0},
      ¬ LocallyCompactSpace (SSet.toTop.obj K) ∧
      ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj K) := by
  sorry

end OMA.S_mo_261908
