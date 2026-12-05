import OMAStatements.S_oeis_a206722
import Mathlib

/-!
# Reduction oeis-a206722.R1: Firoozbakht's conjecture up to 50 and the open tail

The statement is Firoozbakht's conjecture: `p_(n+1) ^ (1/(n+1)) < p_n ^ (1/n)` for every
`n ≥ 1`. The cut is the one of the reduction `Firoozbakht.firoozbakht_conjecture.R1` of this
repository (credit @dogaozden), stated here for this formulation.

* `H1`: `1 ≤ n ≤ 50`, the integer inequalities `p_(n+1) ^ n < p_n ^ (n+1)` on the first `51`
  primes.
* `H2`: `n > 50`, the open tail.
-/

-- Reduction oeis-a206722.R1 of oeis-a206722
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a206722_R1

/-- Firoozbakht's inequality for `1 ≤ n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → ((OMA.S_oeis_a206722.p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) < (OMA.S_oeis_a206722.p n : ℝ) ^ (1 / (n : ℝ))

/-- Firoozbakht's inequality for `n > 50`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → ((OMA.S_oeis_a206722.p (n + 1) : ℝ) ^ (1 / ((n + 1 : ℕ) : ℝ))) < (OMA.S_oeis_a206722.p n : ℝ) ^ (1 / (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a206722.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 50
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a206722_R1
