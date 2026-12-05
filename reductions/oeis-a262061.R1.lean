import OMAStatements.S_oeis_a262061
import Mathlib

/-!
# Reduction oeis-a262061.R1: the weak form of Firoozbakht's conjecture up to 50 and the open tail

The statement is the weaker form of Firoozbakht's conjecture:
`(log p_(n+1) / log p_n) ^ n < e` for every `n ≥ 1`. It follows from Firoozbakht's inequality
`p_(n+1) ^ n < p_n ^ (n+1)` and `(1 + 1/n) ^ n < e`. The range is the one of the reduction
`Firoozbakht.firoozbakht_conjecture.R1` of this repository (credit @dogaozden).

* `H1`: `1 ≤ n ≤ 50`, from the integer inequalities on the first `51` primes.
* `H2`: `n > 50`, the open tail.
-/

-- Reduction oeis-a262061.R1 of oeis-a262061
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a262061_R1

/-- The weak inequality for `1 ≤ n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → (Real.log (OMA.S_oeis_a262061.prime (n + 1)) / Real.log (OMA.S_oeis_a262061.prime n)) ^ n < Real.exp 1

/-- The weak inequality for `n > 50`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → (Real.log (OMA.S_oeis_a262061.prime (n + 1)) / Real.log (OMA.S_oeis_a262061.prime n)) ^ n < Real.exp 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a262061.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 50
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a262061_R1
