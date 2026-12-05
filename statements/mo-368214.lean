import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Canonical commutation relations-bounded vs. unbounded picture

Source: https://mathoverflow.net/questions/368214
Credit: @yhay81

The question starts from self-adjoint operators `Q, P` with `[Q, P] = iI` and says: one can
easily show that in this case `P, Q` cannot be bounded. It then asks about the unbounded
picture and the Stone–von Neumann theorem.

Stated here: that side claim (the Wielandt–Wintner theorem in this setting). On a nonzero
complex Hilbert space `H` there are no bounded self-adjoint operators `Q, P` with
`QP - PQ = i · 1`.

Not stated here: the question about unbounded operators, the Weyl form of the relations and
the Stone–von Neumann theorem.
-/

namespace OMA.S_mo_368214

/-- Bounded self-adjoint operators cannot satisfy `[Q, P] = i I`. -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
      (Q P : H →L[ℂ] H), IsSelfAdjoint Q → IsSelfAdjoint P → Q * P - P * Q ≠ Complex.I • 1 := by
  sorry

end OMA.S_mo_368214
