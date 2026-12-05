import Mathlib

/-!
# A378929: Number of steps it takes for the chain of f(n) = n * d(n) / gcd(n, d(n))^2 to reach a
cycle from a starting number n.

Source: https://oeis.org/A378929
Credit: @Squee451

Data (offset 1): 0, 1, 1, 3, 1, 0, 1, 2, 2, 0, 1, 2, 1, 0, 3, 4, 1, 2, 1, 4, 3, 0, 1, 2, 1, 0, ...

Conjecture (in the entry's comments; the entry is by Viliam Furík, Dec 11 2024): It is
conjectured that every number n eventually ends up in a cycle.
(For example 4 -> 12 -> 2 -> 1 -> 1: three steps to reach the cycle {1}, and a(4) = 3.)

Conventions.
* `d n` is the number of divisors of `n`, and `f n = n * d n / gcd(n, d n)^2`; the division is
  exact for `n ≥ 1` because `gcd(n, d n)^2` divides `n * d n`.
* `orbit n k` is the k-th iterate of `f` starting from `n`.
* "Ends up in a cycle" means that the orbit is eventually periodic: there are `s` and `t > 0`
  with `orbit n (s + k + t) = orbit n (s + k)` for all `k`. The starting numbers are the positive
  integers.
-/

namespace OMA.S_oeis_a378929

/-- The number of divisors of `n`. -/
def d (n : ℕ) : ℕ := n.divisors.card

/-- The map `n ↦ n * d(n) / gcd(n, d(n))^2`. -/
def f (n : ℕ) : ℕ := n * d n / Nat.gcd n (d n) ^ 2

/-- The iterates of `f` starting from `n`. -/
def orbit (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => f (orbit n k)

theorem main : ∀ n : ℕ, 1 ≤ n →
    ∃ s t : ℕ, 0 < t ∧ ∀ k : ℕ, orbit n (s + k + t) = orbit n (s + k) := by
  sorry

end OMA.S_oeis_a378929
