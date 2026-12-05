import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic

/-!
# What is the intersection of all maximal abelian subalgebras of a compact simple Lie algebra, containing a given element?

Source: https://mathoverflow.net/questions/422913 (2022).
Credit: @yhay81

The question asks, for a compact simple real Lie algebra `𝔤` and `x ∈ 𝔤`, for the intersection
of all maximal abelian subalgebras of `𝔤` containing `x`. As an example it states that in
`𝔰𝔬(3)`, for `x ≠ 0`, the only maximal torus containing `x` is the line spanned by `x`.

Stated here: that example, for `𝔰𝔬(3)` realised as the real skew-symmetric `3 × 3` matrices
with the commutator bracket. For `X ≠ 0` in `𝔰𝔬(3)`, an element `Y ∈ 𝔰𝔬(3)` commutes with `X`
if and only if `Y` is a real multiple of `X`. So the centralizer of `X` is the line `ℝ X`,
which is abelian; it is therefore the unique maximal abelian subalgebra containing `X`, and
also the intersection asked for.

Not stated here: the general question for compact simple Lie algebras (a comment answers that
it is the centre of the centralizer) and the descriptions for `𝔰𝔲(n)` and `𝔰𝔬(n)` given in the
comments.
-/

namespace OMA.S_mo_422913

/-- In `𝔰𝔬(3)`, the matrices commuting with a nonzero `X` are exactly the multiples of `X`. -/
theorem main :
    ∀ X : Matrix (Fin 3) (Fin 3) ℝ, X.transpose = -X → X ≠ 0 →
      ∀ Y : Matrix (Fin 3) (Fin 3) ℝ, Y.transpose = -Y →
        (X * Y = Y * X ↔ ∃ c : ℝ, Y = c • X) := by
  sorry

end OMA.S_mo_422913
