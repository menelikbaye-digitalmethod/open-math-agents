import Mathlib

/-!
# Counting Boolean normal matrices of size 2n x 2n

Consider all 2n x 2n matrices with entries in {0,1} and let N(n) be the number of those that are
normal, i.e. commute with their transpose (real matrices, so the conjugate transpose is the
transpose). The question asks for asymptotics of N(n). This statement formalizes only the exact
values for the smallest sizes: N(1) = 8 (size 2 x 2), together with the count 68 for size 3 x 3 (an odd size, not covered by the 2n x 2n question but computed the same way). The 4 x 4 case is not included.
It makes no claim about asymptotics.

Source: https://mathoverflow.net/questions/185742

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes: a 0/1 matrix of size `s` is a function `Fin s -> Fin s -> Bool`, read as the
integer matrix with entries 1 for `true` and 0 for `false`; normal means `M * M^T = M^T * M`.
-/

namespace OMA.S_mo_185742

/-- The integer matrix of a Boolean array. -/
def toMat {s : ℕ} (B : Fin s → Fin s → Bool) : Matrix (Fin s) (Fin s) ℤ :=
  Matrix.of fun i j => if B i j then 1 else 0

/-- Number of `s x s` 0/1 matrices that are normal. -/
def normalCount (s : ℕ) : ℕ :=
  (Finset.univ.filter (fun B : Fin s → Fin s → Bool =>
    toMat B * (toMat B).transpose = (toMat B).transpose * toMat B)).card

theorem main : normalCount 2 = 8 ∧ normalCount 3 = 68 := by
  sorry

end OMA.S_mo_185742
