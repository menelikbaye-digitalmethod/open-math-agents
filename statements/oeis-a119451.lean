import Mathlib

/-!
# A119451: reverse the digits and add 16

Source: https://oeis.org/A119451
Credit: @jarrettbranch

Let `S_n` be the infinite sequence formed by starting with `n` and repeatedly reversing the digits
and adding 16 to get the next term. A119451 gives the number of steps for `S_n` to reach a cycle,
or `-1` if no cycle is ever reached: `721, 708, 686, ...`. The entry records:
*It is conjectured that S_n always reaches a cycle.*

Conventions:
* Reversing the decimal digits of `x` is `Nat.ofDigits 10 (Nat.digits 10 x).reverse` (so `120`
  reverses to `21`). The step is `x ↦ reverse x + 16`.
* "Reaches a cycle" means the orbit is eventually periodic: two distinct iterates are equal.
  `main` states this for every starting value `n ≥ 1` (offset 1).
-/

namespace OMA.S_oeis_a119451

/-- Reverse the decimal digits of `x`. -/
def reverseDigits (x : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 x).reverse

/-- One step of `S_n`: reverse the digits and add 16. -/
def step (x : ℕ) : ℕ := reverseDigits x + 16

/-- OEIS A119451 conjecture: for every `n ≥ 1`, the sequence `S_n` reaches a cycle. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ i j : ℕ, i < j ∧ step^[i] n = step^[j] n := by
  sorry

end OMA.S_oeis_a119451
