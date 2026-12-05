import Mathlib

/-!
# OEIS A343327: a(n+1) = sum of d(a(k)) over k ≤ n with d(a(k)) = d(a(n))

Source: https://oeis.org/A343327
Credit: Sudharsan Rajendiran

A343327 (offset 1): start with `a(1) = 1`; thereafter
`a(n+1) = Sum_{k = 1..n, d(a(k)) = d(a(n))} d(a(k))`, where `d` is the number of divisors (A000005).
Equivalently `a(n+1) = d(a(n)) * #{k ≤ n : d(a(k)) = d(a(n))}`.
The entry conjectures (2021) that the primes, after the first appearance of 2, appear in their natural
order. The first appearance of 2 is `a(3)`, and `a(4) = 2` as well; the prime terms occur at
`n = 3, 4, 6, 14, 42, 507, 1939, ...` with values `2, 2, 3, 5, 7, 11, 13, ...`.

We state: for all indices `4 ≤ i < j`, if `a i` and `a j` are both prime then `a i < a j`
(the prime terms from index 4 on are strictly increasing). Combined with the fact, argued in the
entry, that every prime occurs, this says the primes appear in their natural order.

Conventions: `terms n` is the list `[a(n+1), a(n), ..., a(1)]` (newest first); `a 0 = 0` is junk.
-/

namespace OMA.S_oeis_a343327

/-- The next term after the list `l` (newest first): `d(a(n))` times the number of earlier terms
(including `a(n)`) with the same number of divisors. -/
def next (l : List ℕ) : ℕ :=
  let t := (l.headD 0).divisors.card
  t * (l.filter fun x => x.divisors.card = t).length

/-- `terms n = [a(n+1), ..., a(1)]`. -/
def terms : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => next (terms n) :: terms n

/-- A343327(n) for `n ≥ 1` (and `a 0 = 0`). -/
def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main : ∀ i j : ℕ, 4 ≤ i → i < j → (a i).Prime → (a j).Prime → a i < a j := by
  sorry

end OMA.S_oeis_a343327
