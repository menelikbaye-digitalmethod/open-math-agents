import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic

/-!
# Quadratic forms over symmetric `3×3` matrices

Source: https://mathoverflow.net/questions/98197 (asked in May 2012).
Credit: @yhay81

The question concerns the cone `𝒦` of quadratic forms `q` on the space `Sym₃` of real
symmetric `3 × 3` matrices with `q ≥ 0` on the cone `Λ = {S | det S = 0}`, and asks for the
extremal lines of `𝒦`. Among its "elementary remarks" it says that the form
`q₀(S) = (Tr S)² - 4 (s₁₁ s₂₂ - s₁₂² + s₃₃ s₂₂ - s₂₃² + s₁₁ s₃₃ - s₁₃²)`
is a (non-trivial) element of `𝒦`.

Stated here: that remark, i.e. `q₀(S) ≥ 0` for every real symmetric `3 × 3` matrix `S`
with `det S = 0`. Indices `1, 2, 3` of the source are `0, 1, 2` here.

Not stated here: the description of the extremal lines of `𝒦`, which is the question.
-/

namespace OMA.S_mo_98197

/-- The form `q₀(S) = (Tr S)² - 4 σ₂(S)` of the question. -/
def q0 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (S 0 0 + S 1 1 + S 2 2) ^ 2 -
    4 * (S 0 0 * S 1 1 - S 0 1 ^ 2 + S 2 2 * S 1 1 - S 1 2 ^ 2 + S 0 0 * S 2 2 - S 0 2 ^ 2)

/-- `q₀ ≥ 0` on the singular real symmetric `3 × 3` matrices. -/
theorem main :
    ∀ S : Matrix (Fin 3) (Fin 3) ℝ, S.IsSymm → S.det = 0 → 0 ≤ q0 S := by
  sorry

end OMA.S_mo_98197
