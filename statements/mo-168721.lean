import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic

/-!
# Is finding a single vector in the null space as difficult as discovering the whole null space?

Source: https://mathoverflow.net/questions/168721 (2014).
Credit: @yhay81

The question asks whether finding one nonzero vector in the null space of a real `k × n`
matrix `A` (with `k ≪ n`) costs as much as computing the whole null space. The comments answer
no: take the `k × (k + 1)` submatrix of the first `k + 1` columns, find a nonzero vector in its
kernel, and pad it with zeros in the other `n - k - 1` positions.

The mathematical fact behind that answer is stated here: for every real `k × n` matrix `A`
with `k < n` there is a nonzero `v ∈ ℝⁿ` with `A v = 0` whose entries vanish outside the first
`k + 1` coordinates. No rank assumption is needed.

Not stated here: the complexity claims (the `O(n k²)` cost of Gaussian elimination and the
`O(k³)` cost of the small problem), which are about algorithms, not about matrices.
-/

namespace OMA.S_mo_168721

/-- A real `k × n` matrix with `k < n` has a nonzero null vector supported on the first
`k + 1` coordinates. -/
theorem main :
    ∀ (k n : ℕ), k < n → ∀ A : Matrix (Fin k) (Fin n) ℝ,
      ∃ v : Fin n → ℝ, v ≠ 0 ∧ A.mulVec v = 0 ∧ ∀ j : Fin n, k + 1 ≤ j.val → v j = 0 := by
  sorry

end OMA.S_mo_168721
