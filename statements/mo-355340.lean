import Mathlib

/-!
# Hyperbolic system with no zero eigenvalue

Source: https://mathoverflow.net/questions/355340
Credit: @jaredwilder

READING CHOICES (say every choice you made turning the source into Lean, one per line):
- The assumption is on the n x n real matrix A = A(u) at each state u; u is fixed here.
- No zero eigenvalue is `¬ Module.End.HasEigenvalue (Matrix.toLin' A) 0`.
- The precise content identified in the thread: this assumption is exactly invertibility of A
  (the condition that makes the line x = 0 non-characteristic), stated as `IsUnit A`.
-/

namespace OMA.S_mo_355340

theorem main :
    ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ),
      ¬ Module.End.HasEigenvalue (Matrix.toLin' A) 0 ↔ IsUnit A := by
  sorry

end OMA.S_mo_355340
