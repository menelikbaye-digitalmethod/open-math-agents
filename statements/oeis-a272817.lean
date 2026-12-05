import Mathlib

/-!
# OEIS A272817: distance from the `n`-th highly composite number to the nearest prime or square

Source: https://oeis.org/A272817
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the distance from the `n`-th highly composite number (A002182: `1, 2, 4, 6, 12, 24, …`)
to the nearest prime or square (offset 1: `0, 0, 0, 1, 1, 1, 0, 1, 1, …`, with `a(24) = 11`,
`a(25) = 13`). The entry states the conjecture (B. McEachen, 2025): terms are either `1` or
prime, for `n > 7`.

Conventions:
* `h ≥ 1` is highly composite when it has more divisors than every smaller positive integer;
  the `n`-th one is `Nat.nth IsHighlyComposite (n - 1)` (so the first is `1`).
* Squares are the `r * r` (Mathlib's `IsSquare`, including `0`); the distance from `h` to the
  nearest prime or square is the least `k` such that `h + k` or `h - k` (with `k ≤ h`) is a
  prime or a square. Such a `k` exists (`h` is at distance `≤ h` from `0`), so the infimum below
  is attained.
-/

namespace OMA.S_oeis_a272817

/-- `h` is highly composite: `h ≥ 1` and every `0 < m < h` has fewer divisors. -/
def IsHighlyComposite (h : ℕ) : Prop :=
  0 < h ∧ ∀ m : ℕ, 0 < m → m < h → m.divisors.card < h.divisors.card

/-- `q` is a prime or a square. -/
def PrimeOrSquare (q : ℕ) : Prop :=
  q.Prime ∨ IsSquare q

/-- The distance from `h` to the nearest prime or square. -/
noncomputable def dist (h : ℕ) : ℕ :=
  sInf {k : ℕ | PrimeOrSquare (h + k) ∨ (k ≤ h ∧ PrimeOrSquare (h - k))}

/-- A272817: the distance from the `n`-th highly composite number to the nearest prime or
square. -/
noncomputable def a (n : ℕ) : ℕ :=
  dist (Nat.nth IsHighlyComposite (n - 1))

/-- The conjecture stated in the entry: for `n > 7`, `a(n)` is `1` or a prime. -/
theorem main : ∀ n : ℕ, 7 < n → a n = 1 ∨ (a n).Prime := by
  sorry

end OMA.S_oeis_a272817
