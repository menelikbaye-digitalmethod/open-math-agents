import Mathlib

/-!
# The classical adjoint factors the characteristic polynomial of a 2 by 2 matrix

Source: https://mathoverflow.net/questions/83911
Credit: @t1c1

The question asks for a map sigma of order n on n by n matrices (over an algebraically closed
field) with charpoly M = (X - M)(X - sigma M)...(X - sigma^(n-1) M), and notes that for n = 2 one
can take sigma to be the classical adjoint. `main` states that n = 2 remark: the adjugate is a map
of order 2 (an involution that is not the identity) and (X - M)(X - adj M) is the characteristic
polynomial of M. Convention: both sides live in the polynomial ring over 2 by 2 matrices, the
characteristic polynomial being mapped coefficientwise by the scalar embedding.
-/

namespace OMA.S_mo_83911

theorem main : ∀ (K : Type) [Field K] [IsAlgClosed K],
    (∀ M : Matrix (Fin 2) (Fin 2) K, M.adjugate.adjugate = M) ∧
    (∃ M : Matrix (Fin 2) (Fin 2) K, M.adjugate ≠ M) ∧
    ∀ M : Matrix (Fin 2) (Fin 2) K,
      (Polynomial.X - Polynomial.C M) * (Polynomial.X - Polynomial.C M.adjugate) =
        M.charpoly.map (algebraMap K (Matrix (Fin 2) (Fin 2) K)) := by
  sorry

end OMA.S_mo_83911
