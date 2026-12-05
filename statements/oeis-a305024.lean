import Mathlib

/-!
# OEIS A305024: minimal number of squares, not all 1, summing to prime(n) with prime sum of 4th powers

Source: https://oeis.org/A305024
Credit: Sudharsan Rajendiran

A305024(n), for `n ≥ 1`, is the minimal number of squares `b_i^2`, not all equal to `1`, having as
sum `prime(n)`, such that the sum of their squares `Sum b_i^4` is also prime; `0` if no such
decomposition exists. The entry conjectures that the two initial zeros (`prime(1) = 2`,
`prime(2) = 3`) are the only zeros of the sequence, and that the sequence is bounded. We state both
as a conjunction.

Conventions: `prime(n) = Nat.nth Nat.Prime (n - 1)`. A decomposition is a list `l` of positive
integers `b_i` (zero terms never help minimality, and signs do not matter), with some `b_i ≥ 2`,
`Sum b_i^2 = p` and `Sum b_i^4` prime. `a n` is the least length of such a list, which is `0`
exactly when there is none (`sInf` of the empty set is `0`, and a valid list is nonempty).
-/

namespace OMA.S_oeis_a305024

/-- The `n`-th prime, `n ≥ 1`: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- `l` is a nontrivial decomposition of `p`: positive terms, not all `1`, squares summing to `p`,
fourth powers summing to a prime. -/
def Good (p : ℕ) (l : List ℕ) : Prop :=
  (∀ b ∈ l, 1 ≤ b) ∧ (∃ b ∈ l, 2 ≤ b) ∧ (l.map (· ^ 2)).sum = p ∧ (l.map (· ^ 4)).sum.Prime

/-- A305024(n): the minimal length of a good decomposition of `prime n` (`0` if none). -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | ∃ l : List ℕ, l.length = k ∧ Good (prime n) l}

theorem main : (∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n ≤ 2)) ∧ ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → a n ≤ B := by
  sorry

end OMA.S_oeis_a305024
