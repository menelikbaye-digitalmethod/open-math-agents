import OMAStatements.S_oeis_a252477
import Mathlib

/-!
# Reduction oeis-a252477.R1: Andrica's conjecture up to 50 and the open tail

The statement is Andrica's conjecture: `sqrt p_(n+1) - sqrt p_n < 1` for every `n ≥ 1`. For a
gap `g = p_(n+1) - p_n` it follows from the integer inequality `(g - 1) ^ 2 < 4 p_n`.

* `H1`: `1 ≤ n ≤ 50`, the integer inequalities on the first `51` primes.
* `H2`: `n > 50`, the open tail.
-/

-- Reduction oeis-a252477.R1 of oeis-a252477
-- Credit: @gitprivclaude

namespace OMA.R_oeis_a252477_R1

/-- Andrica's inequality for `1 ≤ n ≤ 50`. -/
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 50 → Real.sqrt (OMA.S_oeis_a252477.pr (n + 1)) - Real.sqrt (OMA.S_oeis_a252477.pr n) < 1

/-- Andrica's inequality for `n > 50`: the open tail. -/
def H2 : Prop := ∀ n : ℕ, 50 < n → Real.sqrt (OMA.S_oeis_a252477.pr (n + 1)) - Real.sqrt (OMA.S_oeis_a252477.pr n) < 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a252477.main := by
  intro h1 h2 n hn
  by_cases c : n ≤ 50
  · exact h1 n hn c
  · exact h2 n (by omega)

end OMA.R_oeis_a252477_R1
