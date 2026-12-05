import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Group.Nat.Even

/-!
# What is the natural module?

Source: https://mathoverflow.net/questions/474694
Credit: @yhay81

The question quotes Lemma 2.9 of Griess, "Elementary abelian p-subgroups of algebraic
groups": if `char K ≠ 2`, `G = Spin(m, K)`, `V` is the natural `m`-dimensional module and
`f ∈ G` is such that `f²` acts as `-1` on `V`, then `m` is even. It asks what the natural
module is; a comment answers that `Spin(m, K)` acts on `V = K^m` through
`Spin(m, K) → SO(m, K)`.

Stated here is the resulting linear-algebra content of the lemma's first claim, for the
standard quadratic form: if `K` is a field with `2 ≠ 0`, and `A` is an `m × m` matrix over `K`
with `A Aᵀ = 1` (orthogonal for the standard form; this includes `SO(m, K)`) and `A² = -1`,
then `m` is even.

Not stated here: the spin group itself, other nondegenerate quadratic forms, and the other
conclusions of the lemma.
-/

namespace OMA.S_mo_474694

theorem main :
    ∀ (K : Type) [Field K], (2 : K) ≠ 0 → ∀ (m : ℕ) (A : Matrix (Fin m) (Fin m) K),
      A * A.transpose = 1 → A * A = -1 → Even m := by
  sorry

end OMA.S_mo_474694
