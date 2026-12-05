import Mathlib

/-!
# A universal operator between separable Banach spaces

Source: https://mathoverflow.net/questions/243413
Credit: @jwr404

We formalize the main question of the post over `ℝ` (matching the reference to `C[0, 1]`):
do there exist separable real Banach spaces `X` and `Y` and a bounded linear operator
`U : X →L[ℝ] Y` such that for all separable real Banach spaces `E` and `F` and every bounded
linear operator `A : E →L[ℝ] F`, there exist bounded linear operators `C : E →L[ℝ] X` and
`B : Y →L[ℝ] F` with `A = B ∘ U ∘ C`? (We leave out the conditional fallback question
restricting `A` to compact operators.)
-/

namespace OMA.S_mo_243413

theorem main :
    ∃ (X Y : Type)
      (instNX : NormedAddCommGroup X) (instSX : NormedSpace ℝ X)
      (instCX : CompleteSpace X) (instSepX : TopologicalSpace.SeparableSpace X)
      (instNY : NormedAddCommGroup Y) (instSY : NormedSpace ℝ Y)
      (instCY : CompleteSpace Y) (instSepY : TopologicalSpace.SeparableSpace Y),
      letI := instNX; letI := instSX; letI := instCX; letI := instSepX
      letI := instNY; letI := instSY; letI := instCY; letI := instSepY
      ∃ U : X →L[ℝ] Y,
        ∀ (E F : Type)
          [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
          [TopologicalSpace.SeparableSpace E]
          [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
          [TopologicalSpace.SeparableSpace F]
          (A : E →L[ℝ] F),
          ∃ (C : E →L[ℝ] X) (B : Y →L[ℝ] F), A = B.comp (U.comp C) := by
  sorry

end OMA.S_mo_243413
