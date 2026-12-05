import Mathlib

/-!
# OEIS A347261: numbers k for which sigma(k)/k = 32/11

Source: https://oeis.org/A347261
Credit: Sudharsan Rajendiran

A347261 (offset 1) lists the numbers `k` with `sigma(k)/k = 32/11`, in increasing order:
924, 2970, 16368, 18018, 268224, 1107161088, ...
A341623 lists the numbers `k` with `sigma(3k) = 8k`: 28, 90, 496, 546, 8128, ...
Timothy L. Tiffin (Aug 2021) conjectures that `a(n) = 33 * A341623(n)` for `n ≥ 1`.

Formalization conventions: `IsA k` is `0 < k ∧ 11 * σ(k) = 32 * k` and `IsB k` is
`0 < k ∧ σ(3k) = 8k`, with `σ = ArithmeticFunction.sigma 1` (`0` is excluded since `σ(0) = 0`).
The `n`-th terms (0-indexed here, so `Nat.nth IsA n = A347261(n+1)`) are `Nat.nth IsA n` and
`Nat.nth IsB n`. The claim is `Nat.nth IsA n = 33 * Nat.nth IsB n` for all `n`; if either set were
finite, `Nat.nth` would return `0` past its last element, and the claim then says that both lists
have the same length with the stated relation term by term.
-/

namespace OMA.S_oeis_a347261

open ArithmeticFunction

/-- `k` is a term of A347261: `σ(k) / k = 32 / 11`. -/
def IsA (k : ℕ) : Prop := 0 < k ∧ 11 * sigma 1 k = 32 * k

/-- `k` is a term of A341623: `σ(3k) = 8k`. -/
def IsB (k : ℕ) : Prop := 0 < k ∧ sigma 1 (3 * k) = 8 * k

theorem main : ∀ n : ℕ, Nat.nth IsA n = 33 * Nat.nth IsB n := by
  sorry

end OMA.S_oeis_a347261
