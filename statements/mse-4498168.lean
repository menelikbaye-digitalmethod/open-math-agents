import Mathlib

/-!
# Equal sums of two eighth powers

Source: https://math.stackexchange.com/questions/4498168
Credit: @jarrettbranch

The question recalls: *It's conjectured that there are no non-trivial solutions to the Diophantine
equation A^8 + B^8 = C^8 + D^8*, and asks for a solution with `(A, B) ≠ (C, D)`.

Conventions:
* Unknowns are positive integers (signs do not matter for eighth powers, and a zero unknown gives
  `x^8 = y^8`, i.e. a trivial solution). A solution is trivial when `{A, B} = {C, D}`.
* `main` states the conjecture: every solution is trivial.
-/

namespace OMA.S_mse_4498168

/-- The conjecture recalled in mse-4498168: `A^8 + B^8 = C^8 + D^8` has only trivial solutions. -/
theorem main : ∀ A B C D : ℕ, 0 < A → 0 < B → 0 < C → 0 < D →
    A ^ 8 + B ^ 8 = C ^ 8 + D ^ 8 → (A = C ∧ B = D) ∨ (A = D ∧ B = C) := by
  sorry

end OMA.S_mse_4498168
