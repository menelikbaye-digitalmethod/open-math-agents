import Mathlib

/-!
# A 3x3 matrix over Z[sqrt(-5)] not similar to one with zero top right entry

Source: https://mathoverflow.net/q/362340
Credit: Sudharsan Rajendiran

The question asks: with R = Z[sqrt(-5)] (a Dedekind domain that is not a PID), does there exist a
matrix A in M_3(R) such that for every g in GL_3(R) the (1,3)-entry of g A g⁻¹ is nonzero?
(Over a PID every such A is similar to a matrix with zero (1,3)-entry.)
The asker states no conjectured answer; following the task convention we state the affirmative
claim as asked: such an A exists.

Conventions: R is `Zsqrtd (-5)`; matrices are indexed by `Fin 3`, so the (1,3)-entry is the
entry at `(0, 2)`; GL_3(R) is `Matrix.GeneralLinearGroup (Fin 3) R`, and for a unit `g` we use
`g.val` for g and `g.inv` for its inverse.
-/

namespace OMA.S_mo_362340

/-- The ring Z[sqrt(-5)]. -/
abbrev R : Type := Zsqrtd (-5)

theorem main :
    ∃ A : Matrix (Fin 3) (Fin 3) R,
      ∀ g : Matrix.GeneralLinearGroup (Fin 3) R, (g.val * A * g.inv) 0 2 ≠ 0 := by
  sorry

end OMA.S_mo_362340
