import Mathlib

/-!
# A276717: least prime `p < n^2` such that `n^2 - p` is a perfect power

Source: https://oeis.org/A276717
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A276717(n) (offset 1) is the least prime `p < n^2` such that `n^2 - p = x^k` for some integers
`x > 1` and `k > 1`, or 1 if such a prime `p` does not exist:
1, 1, 5, 7, 17, 11, 13, 37, 17, 19, 89, 19, 41, 71, 29, 13, ... For instance `a(3) = 5` since
`3^2 - 5 = 2^2`.

Conjecture (OEIS comment, a consequence of a conjecture of Zhi-Wei Sun in A276711):
`a(n) > 1` for all `n > 2` except for `n = 11^3 = 1331`.

Formalization notes:
* `a(n) > 1` means that a suitable prime exists; the statement asks for a prime `p` and
  integers `x > 1`, `k > 1` with `p + x^k = n^2` (so `p < n^2` holds automatically).
* A direct search over `3 <= n <= 1500` finds `n = 1331` as the only value without such a
  prime. The statement is the positive part, for `n > 2` and `n ≠ 1331`.
-/

namespace OMA.S_oeis_a276717

/-- For every `n > 2` other than 1331, `n^2` is a prime plus a perfect power `x^k`, `x, k > 1`. -/
theorem main :
    ∀ n : ℕ, 2 < n → n ≠ 1331 → ∃ p x k : ℕ, p.Prime ∧ 1 < x ∧ 1 < k ∧ p + x ^ k = n ^ 2 := by
  sorry

end OMA.S_oeis_a276717
