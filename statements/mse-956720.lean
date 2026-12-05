import Mathlib

/-!
# The decimal digit sum of `2^m` is eventually larger than any bound

Status: known result (H. G. Senge and E. G. Straus, 1973: an integer has bounded digit sums in
two multiplicatively independent bases only finitely often; `2^m` has binary digit sum `1`).
The answer on the question only gives numerical evidence.

Source: https://math.stackexchange.com/questions/956720
Credit: @ivillar

Question (Math.SE, October 2014). Is the following proved: are there infinitely many positive
integers `m` and an integer `n` such that the sum of digits of `2^m` is at most `n`?

`main` states the answer: no. For every bound `n`, only finitely many positive `m` have decimal
digit sum of `2^m` at most `n`.

Formalization notes:
* The sum of the decimal digits of `N` is `(Nat.digits 10 N).sum`.
* A negative bound `n` would make the set empty, so `n` ranges over `ℕ`.
-/

namespace OMA.S_mse_956720

theorem main : ¬ ∃ n : ℕ, {m : ℕ | 0 < m ∧ (Nat.digits 10 (2 ^ m)).sum ≤ n}.Infinite := by
  sorry

end OMA.S_mse_956720
