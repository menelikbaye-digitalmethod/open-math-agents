import Mathlib

/-!
# OEIS A232210: appending `3`'s to a prime until a prime appears

Source: https://oeis.org/A232210
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `b_k = 33…3` consist of `k ≥ 1` digits `3`. Then `a(n)` is the smallest `k` such that the
concatenation `prime(n) b_k` is prime, or `a(n) = 0` if there is no such prime (offset 1:
`1, 0, 1, 1, 1, 14, 1, 1, …`; e.g. `23` is prime, so `a(1) = 1`, while `33…3` appended to `3` is
always divisible by `3`, so `a(2) = 0`). The entry states the conjecture: for `n ≥ 3`,
`a(n) > 0`. (It also records a counter-conjecture of H. Havermann that `a(2889) = 0`; `main` is
the conjecture as stated.)

Conventions:
* Concatenation is in base 10: appending `b_k` to `p` gives `p · 10^k + b_k`, where
  `b_k = 3 · (10^k - 1) / 9 = (10^k - 1) / 3`.
* `prime(n)` is the `n`-th prime, `Nat.nth Nat.Prime (n - 1)`, so `prime(1) = 2`.
* `a(n) > 0` means that some `k ≥ 1` makes the concatenation prime.
-/

namespace OMA.S_oeis_a232210

/-- The repdigit `33…3` with `k` digits `3`. -/
def threes (k : ℕ) : ℕ :=
  (10 ^ k - 1) / 3

/-- The decimal concatenation of `p` and `b_k = 33…3` (`k` threes). -/
def append3 (p k : ℕ) : ℕ :=
  p * 10 ^ k + threes k

/-- The conjecture stated in the entry: for every `n ≥ 3`, appending some positive number of
`3`'s to `prime(n)` gives a prime. -/
theorem main : ∀ n : ℕ, 3 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ (append3 (Nat.nth Nat.Prime (n - 1)) k).Prime := by
  sorry

end OMA.S_oeis_a232210
