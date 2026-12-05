import Mathlib

/-!
The question asks about Tripathi's formulas for the Frobenius number of three generators. This file
states the classical two-generator case they extend, Sylvester's formula: for coprime m, n > 1 the
largest integer that is not a nonnegative combination of m and n is mn − m − n.

Source: https://mathoverflow.net/questions/292152
-/

namespace OMA.S_mo_292152

/-- The Frobenius number of two coprime generators is mn − m − n. -/
theorem main : ∀ m n : ℕ, Nat.Coprime m n → 1 < m → 1 < n → FrobeniusNumber (m * n - m - n) {m, n} := by
  sorry

end OMA.S_mo_292152
