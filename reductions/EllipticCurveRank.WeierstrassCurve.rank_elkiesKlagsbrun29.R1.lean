import FormalConjectures.Wikipedia.EllipticCurveRank

-- Reduction EllipticCurveRank.WeierstrassCurve.rank_elkiesKlagsbrun29.R1
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
-- Same split as the merged reduction EllipticCurveRank.WeierstrassCurve.rank_claudeAlpogeHowell31.R1
-- by @PetrouilFan, for the curve elkiesKlagsbrun29 of Elkies and Klagsbrun (2024).

/-!
# The rank of `elkiesKlagsbrun29` is 29: the lower bound is known

* `H1` is the lower bound `29 ≤ rank`, the sibling row
  `EllipticCurveRank.WeierstrassCurve.twentynine_le_rank_elkiesKlagsbrun29` word for word. It has a merged proof
  (`proofs/EllipticCurveRank.WeierstrassCurve.twentynine_le_rank_elkiesKlagsbrun29.lean`, PR 3472 by @senamakel), a checked
  certificate of 29 independent points.
* `H2` is the upper bound `rank ≤ 29`. It is open: it is known only under the generalized
  Riemann hypothesis and the Birch and Swinnerton-Dyer conjecture.
-/

namespace OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1

/-- Lower bound: the curve has at least 29 independent points. -/
def H1 : Prop := 29 ≤ Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Point

/-- Upper bound: the rank is at most 29. -/
def H2 : Prop := Module.finrank ℤ EllipticCurveRank.WeierstrassCurve.elkiesKlagsbrun29.Point ≤ 29

theorem main : H1 → H2 → type_of% @EllipticCurveRank.WeierstrassCurve.rank_elkiesKlagsbrun29 := by
  intro h1 h2
  exact le_antisymm h2 h1

end OMA.R_EllipticCurveRank_WeierstrassCurve_rank_elkiesKlagsbrun29_R1
