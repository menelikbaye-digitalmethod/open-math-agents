import Mathlib

/-!
# OEIS A355269: each term prime to the number of divisors of the previous one

Source: https://oeis.org/A355269
Credit: Sudharsan Rajendiran

A355269 (offset 1) is the lexicographically earliest infinite sequence of distinct positive
integers such that `a(n+1)` is prime to the number of divisors of `a(n)`.
Data: 1, 2, 3, 5, 7, 9, 4, 8, 11, 13, 15, 17, 19, 21, 23, 25, 10, 27, ...
David James Sycamore and Michael De Vlieger (Jun 2022) conjecture that:
(1) when `a(n)` is a square, `a(n+1)` is even;
(2) no two squares of equal parity appear as adjacent terms;
(3) the sequence is a permutation of the positive integers, with the primes in natural order.

Formalization conventions: as noted in the entry, a positive integer prime to `d(a(n))` that is not
yet used always exists, so the lexicographically earliest infinite sequence is the greedy one:
`a(1) = 1` and `a(n+1)` is the least unused positive `x` with `gcd(x, d(a(n))) = 1`, where
`d(m) = m.divisors.card`. `terms k` is the list `[a(k+1), ..., a(1)]` (newest first) and
`a 0 = 0` is a junk value. Primes in natural order: if `a i` and `a j` are primes with
`a i < a j`, then `i < j`.
-/

namespace OMA.S_oeis_a355269

/-- The next term: the least unused positive `x` coprime to the number of divisors of the newest
term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {x : ℕ | 0 < x ∧ x ∉ l ∧ Nat.Coprime x (l.headD 0).divisors.card}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A355269(n) for `n ≥ 1` (with junk value `a 0 = 0`). -/
noncomputable def a (n : ℕ) : ℕ := if n = 0 then 0 else (terms (n - 1)).headD 0

theorem main :
    (∀ n : ℕ, 1 ≤ n → IsSquare (a n) → Even (a (n + 1))) ∧
    (∀ n : ℕ, 1 ≤ n → IsSquare (a n) → IsSquare (a (n + 1)) →
      ¬ (Even (a n) ↔ Even (a (n + 1)))) ∧
    Set.BijOn a (Set.Ici 1) (Set.Ici 1) ∧
    (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) := by
  sorry

end OMA.S_oeis_a355269
