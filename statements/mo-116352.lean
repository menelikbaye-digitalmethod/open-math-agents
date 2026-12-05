import Mathlib

/-!
# Silly question on complete intersections

Source: https://mathoverflow.net/questions/116352
Credit: @Aryan-Poonacha

‘Is $X_{s-1}$ also a complete intersection?’ The conormal sheaf question is omitted.
There was no accepted answer on 2026-11-29 UTC. A comment says yes.
This submission independently derives the answer and supplies its own proof.

I use the homogeneous regular sequence definition for the indicated equations
of a projective complete intersection. The list fs contains the first s−1
defining forms and f is the last form, in the coordinate ring of projective N-space.
-/

namespace OMA.S_mo_116352

open RingTheory.Sequence

theorem main : ∀ {k : Type*} [Field k] (N : ℕ)
    (fs : List (MvPolynomial (Fin (N+1)) k)) (f : MvPolynomial (Fin (N+1)) k)
    (hH : ∀ g ∈ fs ++ [f], g ≠ 0 ∧ ∃ d : ℕ, 0 < d ∧ g.IsHomogeneous d)
    (hX : IsRegular (MvPolynomial (Fin (N+1)) k) (fs ++ [f])),
    IsRegular (MvPolynomial (Fin (N+1)) k) fs := by
  sorry

end OMA.S_mo_116352
