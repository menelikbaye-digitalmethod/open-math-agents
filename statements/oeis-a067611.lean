import Mathlib

/-!
# A067611, Conjecture 1 of Ralf Steiner: A071538(6 a(u(k))) = a(u(k)) - u(k) + 1

Source: https://oeis.org/A067611
Credit: @ivillar

Status: open conjecture (Ralf Steiner, Aug 08 2018), as listed in the entry (Conjecture 1).

A067611 (offset 1): numbers of the form 6xy +- x +- y, where x, y are positive integers; data 4, 6,
8, 9, 11, 13, 14, 15, 16, 19, 20, ...
A071538 (offset 1): number of twin prime pairs (p, p+2) with p <= n.

Comment of the entry (Ralf Steiner, Aug 08 2018): Conjecture 1: With u(k) = floor(k(k + 1)/4) one
has A071538(a(u(k))*6) = a(u(k)) - u(k) + 1, for k >= 2 (u > 1). Conjecture 2: In the interval
[T(k-1)+1, T(k)], with T(k) = A000217(k), k >= 2, there exists at least one number that is not a
member of the present sequence.

Formalization notes:
* `IsTerm m`: m = 6xy + x + y, 6xy + x - y, 6xy - x + y or 6xy - x - y for some integers
  x, y >= 1 (computed in ℤ, so there is no truncated subtraction).
* `a j` (j >= 1) is the j-th term in increasing order (`Nat.nth` counts from 0).
* `twinCount n` is A071538(n): the number of primes p <= n with p + 2 prime.
* `main` is Conjecture 1, for every k >= 2, with u(k) = floor(k(k+1)/4) (natural division) and
  the right side computed in ℤ. Conjecture 2, a separate statement of the same comment, is not
  part of `main`.
-/

namespace OMA.S_oeis_a067611

/-- m is a term of A067611: m = 6xy +- x +- y with x, y positive integers. -/
def IsTerm (m : ℕ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧
    ((m : ℤ) = 6 * x * y + x + y ∨ (m : ℤ) = 6 * x * y + x - y ∨
      (m : ℤ) = 6 * x * y - x + y ∨ (m : ℤ) = 6 * x * y - x - y)

/-- A067611(j), j >= 1: the j-th term. -/
noncomputable def a (j : ℕ) : ℕ := Nat.nth IsTerm (j - 1)

/-- A071538(n): the number of twin prime pairs (p, p + 2) with p <= n. -/
def twinCount (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (p + 2).Prime)).card

/-- Steiner's Conjecture 1: for k >= 2, with u = floor(k(k+1)/4),
A071538(6 a(u)) = a(u) - u + 1. -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    ((twinCount (6 * a (k * (k + 1) / 4)) : ℕ) : ℤ) =
      (a (k * (k + 1) / 4) : ℤ) - (k * (k + 1) / 4 : ℕ) + 1 := by
  sorry

end OMA.S_oeis_a067611
