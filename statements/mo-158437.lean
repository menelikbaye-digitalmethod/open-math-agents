import Mathlib

open Matrix

namespace OMA.S_mo_158437

/-- Eliminate the indices labeled by U, then those labeled by W. This gives
the same Schur complement on V as eliminating U and W together. The three
finite types label arbitrary disjoint index sets and need not have the
same sizes or be contiguous in the original matrix. -/
theorem main :
    ∀ (K U V W : Type) [Field K] [Fintype U] [DecidableEq U] [Fintype V]
      [Fintype W] [DecidableEq W]
      (A : Matrix U U K) (B : Matrix U V K) (C : Matrix U W K)
      (D : Matrix V U K) (E : Matrix V V K) (F : Matrix V W K)
      (G : Matrix W U K) (H : Matrix W V K) (I : Matrix W W K),
      IsUnit A.det → IsUnit (I - G * A⁻¹ * C).det →
      IsUnit (fromBlocks A C G I).det ∧
      (E - D * A⁻¹ * B) -
          (F - D * A⁻¹ * C) * (I - G * A⁻¹ * C)⁻¹ * (H - G * A⁻¹ * B) =
        E - fromCols D F * (fromBlocks A C G I)⁻¹ * fromRows B H := by
  sorry

end OMA.S_mo_158437
