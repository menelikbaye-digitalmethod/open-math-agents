import Mathlib

/-!
# OEIS A352582: primes of the form k^2+1 as f(n) + q*f(n+1)

Source: https://oeis.org/A352582
Credit: Sudharsan Rajendiran

Let `f(n) = A002496(n)` be the `n`-th prime of the form `k^2 + 1` (offset 1: 2, 5, 17, 37, ...).
A352582 is the two-column array whose `n`-th row is the least pair `(p, q)` with
`f(p) = f(n) + q*f(n+1)`. The entry conjectures: given an integer `n`, there always exists a pair
`(p, q)` such that `f(p) = f(n) + q*f(n+1)`. We state this conjecture.

Conventions: `IsP m` says `m` is a prime of the form `k^2 + 1`, and `f n = Nat.nth IsP (n - 1)`
(offset 1; `Nat.nth` is 0-indexed). The existence of an index `p` with `f(p) = f(n) + q*f(n+1)` is
stated equivalently as `IsP (f n + q * f (n + 1))`, with `q ≥ 1` (for `q = 0` the pair `(n, 0)` is
trivial, and `q < 0` gives a value below `0`, since `f(n) < f(n+1)`). If there were only finitely many
such primes, `Nat.nth` would return `0` for large indices and the statement would fail, matching the
remark in the entry that the conjecture implies infinitely many primes of the form `k^2 + 1`.
-/

namespace OMA.S_oeis_a352582

/-- `m` is a prime of the form `k^2 + 1`. -/
def IsP (m : ℕ) : Prop := m.Prime ∧ ∃ k : ℕ, m = k ^ 2 + 1

/-- A002496(n) for `n ≥ 1`: the `n`-th prime of the form `k^2 + 1`. -/
noncomputable def f (n : ℕ) : ℕ := Nat.nth IsP (n - 1)

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ q : ℕ, 1 ≤ q ∧ IsP (f n + q * f (n + 1)) := by
  sorry

end OMA.S_oeis_a352582
