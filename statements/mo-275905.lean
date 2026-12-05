import Mathlib

namespace OMA.S_mo_275905

/-- A trace bound for the absolute values of the diagonal entries of
the product D A D A D A B, using the traces of two Gram matrices.
Source: https://mathoverflow.net/questions/275905 -/
theorem main :
    ∀ (n : ℕ) (A B D : Matrix (Fin n) (Fin n) ℂ),
      A.IsHermitian → B.IsHermitian → D.IsDiag →
      ∀ i : Fin n,
        ‖(((D * A) ^ 3) * B) i i‖ ≤
          (Real.sqrt (((D * A).conjTranspose * (D * A)).trace.re)) ^ 3 *
            Real.sqrt ((B.conjTranspose * B).trace.re) := by
  sorry

end OMA.S_mo_275905
