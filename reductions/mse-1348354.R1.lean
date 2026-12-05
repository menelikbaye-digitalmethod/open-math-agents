import OMAStatements.S_mse_1348354
import Mathlib
/-!
# Reduction mse-1348354.R1: split at 150
Brocard's problem: `n! + 1 = m²` only for `n = 4, 5, 7`. `H1` covers `n ≤ 150` (each `n! + 1` lies strictly between consecutive squares); `H2` is the open range `n > 150`.
-/
-- Credit: @dogaozden
namespace OMA.R_mse_1348354_R1

/-- The finite range `n ≤ 150`. -/
def H1 : Prop := ∀ n m : ℕ, n ≤ 150 → n.factorial + 1 = m ^ 2 → n = 4 ∨ n = 5 ∨ n = 7

/-- The remaining range `n > 150` (the open core). -/
def H2 : Prop := ∀ n m : ℕ, 150 < n → n.factorial + 1 = m ^ 2 → n = 4 ∨ n = 5 ∨ n = 7

theorem main : H1 → H2 → type_of% @OMA.S_mse_1348354.main := by
  intro h1 h2 n m h
  by_cases hn : n ≤ 150
  · exact h1 n m hn h
  · exact h2 n m (by omega) h

end OMA.R_mse_1348354_R1
