import Mathlib

/-!
# The Sierpiński problem in base 6

Source: https://oeis.org/A250204
Credit: @jarrettbranch

`A250204(n)` is the least `k > 0` such that `n·6^k + 1` is prime, or `0` if there is none. For
`n ≡ 4 (mod 5)` every `n·6^k + 1` is divisible by `5`, and `174308·6^k + 1` always has a factor in
`{7, 13, 31, 37, 97}`. *Conjecture: if `n` is not in the form `5k+4` and `n < 174308`, then
`a(n) > 0`.*

Conventions:
* `n` ranges over the positive integers (the sequence starts at `n = 1`).
* `main` states the conjecture: for `1 ≤ n < 174308` with `n mod 5 ≠ 4` there is `k > 0` with
  `n·6^k + 1` prime.
-/

namespace OMA.S_oeis_a250204

/-- The conjecture of A250204. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n < 174308 → n % 5 ≠ 4 → ∃ k : ℕ, 0 < k ∧ (n * 6 ^ k + 1).Prime := by
  sorry

end OMA.S_oeis_a250204
