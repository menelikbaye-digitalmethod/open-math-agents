import Mathlib

/-!
# A036261: Gilbreath's conjecture

Source: https://oeis.org/A036261
Credit: @stoyanov-x

Row 0 is the sequence of primes. Each later row consists of the absolute
differences of consecutive entries in the preceding row. The source states the
conjecture that the leading term of every row after row 0 is 1.
-/

namespace OMA.S_oeis_a036261

/-- Entry `j` of row `i` in the Gilbreath difference array. -/
noncomputable def gilbreath (i j : ℕ) : ℕ :=
  match i with
  | 0 => Nat.nth Nat.Prime j
  | i + 1 => Nat.dist (gilbreath i (j + 1)) (gilbreath i j)

theorem main : ∀ n : ℕ, gilbreath (n + 1) 0 = 1 := by
  sorry

end OMA.S_oeis_a036261
