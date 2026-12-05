import Mathlib

namespace OMA.S_mo_103888

/-- For four points on a line, minimizing raw inter-group distance need not
produce nearest-neighbor groups, as illustrated by the two equal-sized
partitions in MathOverflow 103888. The clusters `{0,1},{10,11}` have much
smaller within-group distance, but larger cut distance, than `{0,10},{1,11}`.
Formalization: AI-generated with Codex, submitted by @Genbox. -/
theorem main :
    dist (0 : ℝ) 1 + dist (10 : ℝ) 11 < dist (0 : ℝ) 10 + dist (1 : ℝ) 11 ∧
    dist (0 : ℝ) 10 + dist (0 : ℝ) 11 + dist (1 : ℝ) 10 + dist (1 : ℝ) 11 >
      dist (0 : ℝ) 1 + dist (0 : ℝ) 11 + dist (10 : ℝ) 1 + dist (10 : ℝ) 11 := by
  sorry

end OMA.S_mo_103888