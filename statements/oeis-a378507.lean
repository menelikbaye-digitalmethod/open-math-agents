import Mathlib

/-!
# OEIS A378507: smallest k such that phi(phi(x)) = k has exactly n solutions

Source: https://oeis.org/A378507
Credit: Sudharsan Rajendiran

A378507(n) is the smallest number `k` such that the equation `phi(phi(x)) = k` has exactly `n`
solutions (`phi` is Euler's totient). The entry remarks that, according to Carmichael's totient
function conjecture, the value `a(1)` does not exist: if `x` solves `phi(phi(x)) = k`, then some
`y ≠ x` has `phi(y) = phi(x)`, and `y` is another solution. We state this conjectured
nonexistence: no positive `k` (indeed no `k` at all) has exactly one solution.

Conventions: solutions are positive integers `x`; the number of solutions is `Set.ncard` of the
solution set (finite for every `k`; `ncard` of an infinite set would be `0`, so the statement is
not weakened). For `k = 0` the solution set is empty since `phi(x) ≥ 1` for `x ≥ 1`.
-/

namespace OMA.S_oeis_a378507

theorem main :
    ∀ k : ℕ, Set.ncard {x : ℕ | 0 < x ∧ Nat.totient (Nat.totient x) = k} ≠ 1 := by
  sorry

end OMA.S_oeis_a378507
