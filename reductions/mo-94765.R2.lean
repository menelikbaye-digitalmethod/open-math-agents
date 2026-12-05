import OMAStatements.S_mo_94765
import Mathlib
/-!
# Reduction mo-94765.R2: split at 60
For `a < b`, neither divisible by `10`, some `0 < n < b` separates the digit sums of `na` and `nb`. `H1` settles `b ≤ 60` with explicit multipliers `n` (digit sums by kernel computation); `H2` is the open range `b > 60`.
-/
-- Credit: @dogaozden
namespace OMA.R_mo_94765_R2
open OMA.S_mo_94765
/-- The finite range `b ≤ 60`. -/
def H1 : Prop := ∀ a b : ℕ, a < b → b ≤ 60 → a % 10 ≠ 0 → b % 10 ≠ 0 → ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n * a) ≠ digitSum (n * b)

/-- The remaining range `b > 60` (the open core). -/
def H2 : Prop := ∀ a b : ℕ, a < b → 60 < b → a % 10 ≠ 0 → b % 10 ≠ 0 → ∃ n : ℕ, 0 < n ∧ n < b ∧ digitSum (n * a) ≠ digitSum (n * b)

theorem main : H1 → H2 → type_of% @OMA.S_mo_94765.main := by
  intro h1 h2 a b hab ha hb
  by_cases h : b ≤ 60
  · exact h1 a b hab h ha hb
  · exact h2 a b hab (by omega) ha hb

end OMA.R_mo_94765_R2
