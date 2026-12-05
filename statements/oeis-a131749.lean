import Mathlib

/-!
# A131749: the semiprime Gilbreath transform

Source: https://oeis.org/A131749
Credit: @stoyanov-x

Row 0 lists the semiprimes, meaning naturals with exactly two prime factors
counted with multiplicity. Each later row consists of absolute differences of
consecutive entries in the preceding row. The source conjectures that every
leading term after the second row is either 0 or 1.
-/

namespace OMA.S_oeis_a131749

/-- A natural number is semiprime when it has two prime factors with multiplicity. -/
def IsSemiprime (n : ℕ) : Prop :=
  n.primeFactorsList.length = 2

/-- Entry `j` of row `i` in the semiprime Gilbreath array. -/
noncomputable def table (i j : ℕ) : ℕ :=
  match i with
  | 0 => Nat.nth IsSemiprime j
  | i + 1 => Nat.dist (table i (j + 1)) (table i j)

theorem main : ∀ n : ℕ, 1 < n → table n 0 = 0 ∨ table n 0 = 1 := by
  sorry

end OMA.S_oeis_a131749
