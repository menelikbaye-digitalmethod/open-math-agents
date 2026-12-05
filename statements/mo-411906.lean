import Mathlib

/-!
# An algebraic singularity studied by Thom whose link does not bound a stably almost complex manifold in the 12-ball
Source: https://mathoverflow.net/questions/411906
Ask: Is that the correct definition of a complex cone or am I way off base here?
Left out: The subsequent construction of an element of π₁₁(MU(2)) from the link of the singularity.
The question had no accepted answer when read on 2026-11-29. Both the answer and proof here are this submissions own and are not taken from the source.
Credit: @Aryan-Poonacha
Read the matrix entries row by row as the four coordinates of v followed by x and y.
The affine cone is the union of the complex lines through rank-one representatives of V.
-/

namespace OMA.S_mo_411906

def proposed : Set (Matrix (Fin 2) (Fin 3) ℂ) :=
  {A | ((Complex.normSq (A 0 0) + Complex.normSq (A 0 1) +
          Complex.normSq (A 0 2) + Complex.normSq (A 1 0) : ℝ) : ℂ) +
        (A 1 1) ^ 2 + (A 1 2) ^ 2 = 0}

def cone : Set (Matrix (Fin 2) (Fin 3) ℂ) :=
  {A | ∃ (B : Matrix (Fin 2) (Fin 3) ℂ) (z : ℂ),
    B.rank = 1 ∧ A = z • B}

theorem main : proposed ≠ cone := by
  sorry

end OMA.S_mo_411906
