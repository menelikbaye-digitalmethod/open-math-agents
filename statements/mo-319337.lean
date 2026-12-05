import Mathlib

/-!
# Largest affine subspace of orthogonal 4 by 4 matrices over F_2

Source: https://mathoverflow.net/questions/319337
Credit: @t1c1

The question asks for the largest dimension k of an affine subspace (a coset of a linear
subspace) of M_n(F_2) contained in O(n), the set of matrices A with A * A^T = 1. A comment bounds
k by [n/2]^2, notes that the bound is attained for n = 2, 3, and finds only k = 2 for n = 4.
`main` states the case n = 4: the largest k is 3. An affine subspace is a nonempty Mathlib
`AffineSubspace` of the matrix space over `ZMod 2`; its dimension is the `finrank` of its direction.
-/

namespace OMA.S_mo_319337

theorem main : IsGreatest {k : ℕ | ∃ W : AffineSubspace (ZMod 2) (Matrix (Fin 4) (Fin 4) (ZMod 2)),
    (W : Set (Matrix (Fin 4) (Fin 4) (ZMod 2))).Nonempty ∧
    (∀ A ∈ W, A * A.transpose = 1) ∧ Module.finrank (ZMod 2) W.direction = k} 3 := by
  sorry

end OMA.S_mo_319337
