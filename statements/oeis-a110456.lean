import Mathlib

/-!
# OEIS A110456: largest prime obtained by concatenating the parts of a distinct partition of n

Source: https://oeis.org/A110456
Credit: Sudharsan Rajendiran

A110456(n) is the largest prime obtained by concatenating (in decimal, in some order) the parts of a
partition of `n` into distinct parts, or `0` if no such prime exists. The entry conjectures that
`a(n) = 0` only for `n = 1` or `n` divisible by `3` with `n > 3`. We state: for every `n >= 1`,
`a(n) = 0` if and only if `n = 1` or (`3` divides `n` and `n > 3`).

Conventions: offset 1. A distinct partition of `n` in a chosen order is a duplicate-free list `l` of
positive integers with sum `n` (all orderings are allowed); `concat l` is the number whose decimal
expansion is the concatenation of the decimal expansions of the entries of `l`, from left to right.
There are finitely many such lists, so the set of obtainable primes is finite and `sSup` is its
maximum, or `0` when it is empty.
-/

namespace OMA.S_oeis_a110456

/-- Decimal concatenation of the entries of a list of positive integers, left to right. -/
def concat (l : List ℕ) : ℕ :=
  l.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) 0

/-- A110456(n): the largest prime `concat l` over duplicate-free lists `l` of positive integers
summing to `n`, or `0` if there is none. -/
noncomputable def a (n : ℕ) : ℕ :=
  sSup {q : ℕ | q.Prime ∧ ∃ l : List ℕ, l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ concat l = q}

theorem main : ∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ n = 1 ∨ (3 ∣ n ∧ 3 < n)) := by
  sorry

end OMA.S_oeis_a110456
