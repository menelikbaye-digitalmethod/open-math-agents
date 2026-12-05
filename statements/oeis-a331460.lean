import Mathlib

/-!
# OEIS A331460: a Collatz-like map with modulus 7

Source: https://oeis.org/A331460
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Row `n` of the irregular triangle is the result of iterating the operation `f(n) = n/7` if
`n ≡ 0 (mod 7)`, otherwise `f(n) = 7 (n + ⌈n/7⌉)`, terminating at the first occurrence of `1`
(offset 1; e.g. row 2 is `2, 21, 3, 28, 4, 35, 5, 42, 6, 49, 7, 1`). This is the operation
`C(n, m)` of the entry with `m = 7`. The entry states the conjecture: for any number `n ≥ 1`
there exists a `k` such that `f^k(n) = 1`, where `f^0(n) = n` and `f^(k+1)(n) = f(f^k(n))`.

Conventions:
* `f` acts on natural numbers; `⌈n/7⌉` is `(n + 6) / 7` with floor division, and `f^k` is the
  iterate `f^[k]`.
-/

namespace OMA.S_oeis_a331460

/-- The map of A331460: `n/7` if `7 ∣ n`, and `7 (n + ⌈n/7⌉)` otherwise. -/
def f (n : ℕ) : ℕ :=
  if n % 7 = 0 then n / 7 else 7 * (n + (n + 6) / 7)

/-- The conjecture stated in the entry: every trajectory starting at `n ≥ 1` reaches `1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_oeis_a331460
