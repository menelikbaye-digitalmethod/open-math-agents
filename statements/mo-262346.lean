import Mathlib

namespace OMA.S_mo_262346

/-- https://mathoverflow.net/questions/262346
Partition variables into q blocks and make variables within each block
identical, with distinct blocks uncorrelated. The resulting correlation
matrix is positive semidefinite, has diagonal one, vanishes across blocks,
and has rank at most q. Small blocks yield sparse rows even for p much
larger than q. -/
theorem main : ∀ (p q : ℕ) (block : Fin p → Fin q),
    let R : Matrix (Fin p) (Fin p) ℝ := (1 : Matrix (Fin q) (Fin q) ℝ).submatrix block block
    R.PosSemidef ∧ R.rank ≤ q ∧ (∀ i, R i i = 1) ∧
      (∀ i j, block i ≠ block j → R i j = 0) := by
  sorry

end OMA.S_mo_262346
