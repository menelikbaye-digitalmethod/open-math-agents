import Mathlib

/-!
# OEIS A090892: solutions of a floor equation with r = √2

Source: https://oeis.org/A090892
`a n` lists the solutions `x` of `⌊x r ⌊x / r⌋⌋ = ⌊(x / r) ⌊x r⌋⌋` with `r = √2`. The entry
says: It seems that `a(n) = 2n + o(n)`; conjecture: `a(n) = 2n + O(1)`.

Reading. The `o(n)` part is only phrased as an observation (it seems), so the conjecture proper
is the `O(1)` claim, which is the one stated here (it also implies the `o(n)` claim).

Conventions. Solutions are natural numbers `x`, listed in increasing order from `a 0`
(offset `0`, data `0, 1, 2, 3, 6, 9, 10, ...`); `O(1)` means `|a(n) - 2n| ≤ C` for a
constant `C`.
-/

namespace OMA.S_oeis_a090892

open Real

/-- `x` solves the floor equation with `r = √2`. -/
def P (x : ℕ) : Prop :=
  ⌊(x : ℝ) * √2 * ⌊(x : ℝ) / √2⌋⌋ = ⌊(x : ℝ) / √2 * ⌊(x : ℝ) * √2⌋⌋

theorem main : ∃ C : ℝ, ∀ n : ℕ, |(Nat.nth P n : ℝ) - 2 * n| ≤ C := by
  sorry

end OMA.S_oeis_a090892
