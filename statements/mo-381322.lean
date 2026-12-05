import Mathlib

/-!
# Is every element of sp_4(F) conjugate to an upper triangular matrix?

Source: https://mathoverflow.net/questions/381322

Formalisation notes.
* As in the question, an element of sp_4(F) is written in 2 x 2 blocks as
  M = [[A, B], [C, -A^T]] with A, B, C in M_2(F) and B, C symmetric. Rows and
  columns are indexed by Fin 2 ⊕ Fin 2, so that `Matrix.fromBlocks` builds a
  4 x 4 matrix from its four 2 x 2 blocks.
* Sp(4, F) is the group of Q with Q^T J Q = J, where J = [[0, I], [-I, 0]] is
  the matrix of the question. The question prints the condition as
  J^T Q J = Q, an evident typo for the standard Q^T J Q = J, which is used here.
* The upper triangular form is [[A', B'], [0, -A'^T]] with A', B' in M_2(F).
  The question does not ask for B' to be symmetric (it is automatically, since
  Q M Q^-1 again lies in sp_4(F)), so no condition is put on B'.
* The question opens with: let F be a field. Its claim is formalised for every
  field F (a type with a `Field` instance). The remark that one may assume F
  algebraically closed and sp_4(F) semisimple is an offered simplification,
  not part of the claim, and is left out; so is the stated special interest
  in fields of prime characteristic. The follow-up request for normal
  forms of the orbits and for references is also left out.
-/

namespace OMA.S_mo_381322

open Matrix

theorem main :
    ∀ (F : Type) [Field F] (A B C : Matrix (Fin 2) (Fin 2) F), Bᵀ = B → Cᵀ = C →
      ∃ Q : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) F,
        Qᵀ * fromBlocks 0 1 (-1) 0 * Q = fromBlocks 0 1 (-1) 0 ∧
        ∃ A' B' : Matrix (Fin 2) (Fin 2) F,
          Q * fromBlocks A B C (-Aᵀ) * Q⁻¹ = fromBlocks A' B' 0 (-A'ᵀ) := by
  sorry

end OMA.S_mo_381322
