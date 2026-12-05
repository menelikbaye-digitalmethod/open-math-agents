import Mathlib

/-!
# OEIS A111183: first differences of `prime(x) - π(x)`

Source: https://oeis.org/A111183
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

Let `g(x) = prime(x) - π(x)` for `x ≥ 1`, where `prime(x)` is the `x`-th prime and `π(x)` the
number of primes `≤ x`. Then `a(n) = g(x)` for the least `x` such that `g(x + 1) - g(x) = n`
(offset 1: `2, 3, 5, 15, 47, 19, 339, 80, 168, 128, …`). The entry states the conjecture:
`a(n)` exists for every `n`.

Conventions:
* `prime(x)` is `Nat.nth Nat.Prime (x - 1)` (so `prime(1) = 2`), and `π(x)` is
  `Nat.primeCounting x`. Differences are taken in `ℤ`.
* `a(n)` exists exactly when some `x ≥ 1` has `g(x + 1) - g(x) = n`; the offset is 1, so the
  conjecture is about every `n ≥ 1`.
-/

namespace OMA.S_oeis_a111183

/-- `g(x) = prime(x) - π(x)`, with `prime(1) = 2`. -/
noncomputable def g (x : ℕ) : ℤ :=
  (Nat.nth Nat.Prime (x - 1) : ℤ) - (Nat.primeCounting x : ℤ)

/-- The conjecture stated in the entry: every `n ≥ 1` is a first difference `g(x + 1) - g(x)`
for some `x ≥ 1`, i.e. `a(n)` exists. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ x : ℕ, 1 ≤ x ∧ g (x + 1) - g x = n := by
  sorry

end OMA.S_oeis_a111183
