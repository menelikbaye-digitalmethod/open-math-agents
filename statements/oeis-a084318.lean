import Mathlib

/-!
# OEIS A084318: iterate the concatenation of distinct prime factors until a fixed point

Source: https://oeis.org/A084318
Credit: Sudharsan Rajendiran

A084317(n) is the decimal concatenation of the distinct prime factors of `n` in increasing order
(with the convention `A084317(1) = 0`); e.g. `A084317(2520) = 2357`. A084318(n) (offset 1) is the
fixed point reached by iterating A084317 starting at `n`. The entry conjectures that a fixed point
always exists; we state that for every `n ≥ 1` some iterate of A084317 starting at `n` is a fixed
point of A084317.

Conventions: the concatenation of a list of numbers `[p_1, ..., p_r]` is computed left to right by
`acc ↦ acc * 10^(number of decimal digits of p) + p`, starting from `0` (so the empty list gives
`0`, matching `A084317(1) = 0`). The distinct prime factors are `Nat.primeFactors n`, sorted
increasingly with `Finset.sort`.
-/

namespace OMA.S_oeis_a084318

/-- Decimal concatenation of a list of natural numbers. -/
def concat (l : List ℕ) : ℕ :=
  l.foldl (fun acc p => acc * 10 ^ (Nat.digits 10 p).length + p) 0

/-- A084317(n): the concatenation of the distinct prime factors of `n` in increasing order. -/
def f (n : ℕ) : ℕ := concat (n.primeFactors.sort (· ≤ ·))

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f (f^[k] n) = f^[k] n := by
  sorry

end OMA.S_oeis_a084318
