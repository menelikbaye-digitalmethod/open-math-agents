import Mathlib

/-!
# OEIS A330073: a Collatz-like map with modulus 5

Source: https://oeis.org/A330073
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Row `n` of the irregular triangle is the trajectory of `n` under the map
`f(n) = n/5` if `n ≡ 0 (mod 5)`, otherwise `f(n) = 5 (⌊n/5⌋ + n + 1)`, terminating at the first
occurrence of `1` (offset 1; e.g. row 2 is `2, 15, 3, 20, 4, 25, 5, 1`). This is the operation
`C(n, m)` of the entry with `m = 5` (`m = 2` gives the Collatz map). The entry states the
conjecture: for any initial value `n ≥ 1` there is a number `k` such that `f^k(n) = 1`, where
`f^0(n) = n` and `f^k(n) = f(f^(k-1)(n))`.

Conventions:
* `f` acts on natural numbers with `/` the floor division; `f^k` is the iterate `f^[k]`.
-/

namespace OMA.S_oeis_a330073

/-- The map of A330073: `n/5` if `5 ∣ n`, and `5 (⌊n/5⌋ + n + 1)` otherwise. -/
def f (n : ℕ) : ℕ :=
  if n % 5 = 0 then n / 5 else 5 * (n / 5 + n + 1)

/-- The conjecture stated in the entry: every trajectory starting at `n ≥ 1` reaches `1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_oeis_a330073
