import Mathlib

/-!
# OEIS A064709: runs of consecutive numbers with exactly two distinct prime factors

Source: https://oeis.org/A064709
Credit: Sudharsan Rajendiran

A064709(n) is the initial term of the first run of exactly `n` consecutive numbers each having
exactly 2 distinct prime factors (data 6, 14, 20, 33, 54, 91, 323, 141). As noted in the entry,
Eggleton and MacDougall proved that no terms exist beyond `a(9)` and conjectured that `a(9)` does
not exist, i.e. that there are no 9 consecutive numbers with exactly two distinct prime factors.

Conventions: the number of distinct prime factors of `m` is `m.primeFactors.card` (so 0 has none).
A run of exactly 9 exists iff some 9 consecutive numbers all have two distinct prime factors (runs
of 10 or more are excluded by the cited theorem, and in any case contain 9 consecutive such
numbers), so the conjecture is stated as the nonexistence of 9 consecutive such numbers.
-/

namespace OMA.S_oeis_a064709

theorem main : ¬ ∃ m : ℕ, ∀ i : ℕ, i < 9 → (m + i).primeFactors.card = 2 := by
  sorry

end OMA.S_oeis_a064709
