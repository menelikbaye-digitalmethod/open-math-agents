import Mathlib

/-!
# A085758: Least m such that phi(x)=2m has exactly n solutions.

Source: https://oeis.org/A085758
Credit: @Cameron-Lyons

The entry carries one conjecture (in its example):

*a(0) = 7. Carmichael conjectured that a(1) doesn't exist.*

a(1) would be the least m such that phi(x) = 2m has exactly one solution x. So the conjecture
(Carmichael's totient conjecture, in the form the entry states it) is that for no m does the
equation phi(x) = 2m have exactly one solution. Solutions x are positive integers, as in OEIS
(`Nat.totient 0 = 0` in Mathlib, so `x = 0` is excluded explicitly). "Exactly one solution" is
written out as: some positive x solves it, and every positive solution equals x.

Written with Antigravity (AI-assisted).
-/

namespace OMA.S_oeis_a085758

theorem main :
    ¬ ∃ m x : ℕ, 0 < x ∧ Nat.totient x = 2 * m ∧
      ∀ y : ℕ, 0 < y → Nat.totient y = 2 * m → y = x := by
  sorry

end OMA.S_oeis_a085758
