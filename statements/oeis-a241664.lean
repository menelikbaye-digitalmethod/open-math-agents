import Mathlib

/-!
# OEIS A241664: iterations of the Schemmel totient A058026 needed to reach 0 or 1

Source: https://oeis.org/A241664
Credit: Sudharsan Rajendiran

A058026(n) is the number of positive integers `k ≤ n` with `gcd(k, n) = gcd(k+1, n) = 1`.
A241664(n) (offset 1) is the number of iterations of A058026 needed to reach either `0` or `1`.
The author of the entry conjectures that for odd `n > 3`, `a(n) ≥ log((49/15) n) / log 7`.

Conventions: `steps fuel m` iterates A058026 from `m` until a value `≤ 1` is reached, counting the
iterations, with at most `fuel` iterations. For `m ≥ 2`, `k = m` is never counted (as
`gcd(m, m) = m > 1`), so A058026(m) < m; hence the iteration from `n` reaches a value `≤ 1` within `n`
steps and `a n = steps n n` is the exact count.
-/

namespace OMA.S_oeis_a241664

/-- A058026(n): the number of `1 ≤ k ≤ n` with `gcd(k, n) = gcd(k+1, n) = 1`. -/
def schemmel (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).filter fun k => Nat.gcd k n = 1 ∧ Nat.gcd (k + 1) n = 1).card

/-- Number of iterations of `schemmel` from `m` until a value `≤ 1`, using at most `fuel` steps. -/
def steps : ℕ → ℕ → ℕ
  | 0, _ => 0
  | fuel + 1, m => if m ≤ 1 then 0 else 1 + steps fuel (schemmel m)

/-- A241664(n). -/
def a (n : ℕ) : ℕ := steps n n

theorem main : ∀ n : ℕ, 3 < n → Odd n →
    Real.log (49 / 15 * (n : ℝ)) / Real.log 7 ≤ (a n : ℝ) := by
  sorry

end OMA.S_oeis_a241664
