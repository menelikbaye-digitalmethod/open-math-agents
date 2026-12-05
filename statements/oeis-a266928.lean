import Mathlib

/-!
# OEIS A266928: a Collatz variant dividing by the smallest even semiprime divisor

Source: https://oeis.org/A266928
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Start with any number `n`. If `n` is even, divide it by `2p`, where `2p` is the smallest semiprime
dividing `n`; otherwise multiply it by `3` and add `1`. `a(n)` is the number of steps needed to
reach `1` or `2` (offset 1: `0, 0, 2, 1, 3, 1, 2, 1, 4, …`; e.g.
`83 → 250 → 25 → 76 → 19 → 58 → 1`, so `a(83) = 6`). The entry notes that the trajectory of
`2^(2m+1)` ends at `2`, and states the conjecture: all positive integers `n` not of the form
`2^(2m+1)` eventually reach `1`.

Conventions:
* For even `x`, the even semiprimes dividing `x` are the `2p` with `p` prime and `p ∣ x / 2`, so
  the smallest is `2 · minFac (x / 2)` when `x / 2 > 1`. When `x = 2` no semiprime divides `x`
  and the process stops; the map is then taken to fix `2`. Since the process also stops at `1`,
  `n` eventually reaches `1` exactly when some iterate `f^[k] n` equals `1`.
* `f^k` is the iterate `f^[k]`; reaching `1` means `f^[k] n = 1` for some `k`.
-/

namespace OMA.S_oeis_a266928

/-- One step: `3x + 1` for odd `x`; for even `x`, divide by the smallest semiprime `2p` dividing
`x` (and stop at `2`, which has no such divisor). -/
def f (x : ℕ) : ℕ :=
  if x % 2 = 1 then 3 * x + 1
  else if x / 2 ≤ 1 then x
  else x / (2 * Nat.minFac (x / 2))

/-- The conjecture stated in the entry: every `n ≥ 1` that is not of the form `2^(2m+1)` reaches
`1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (∀ m : ℕ, n ≠ 2 ^ (2 * m + 1)) → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_oeis_a266928
