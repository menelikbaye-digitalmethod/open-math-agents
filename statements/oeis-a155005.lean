import Mathlib

/-!
# A155005: Smallest number having exactly n divisors that are contained in its decimal representation

Source: https://oeis.org/A155005
Author of the entry: Reinhard Zumkeller, Jan 18 2009.

Conjecture (from the entry): "Conjecture: a(5+5n)=1125*10^n for n>0.
[Robert G. Wilson v, Jan 23 2009]"

Formalization notes.
* Offset 1. `count m` is A121041(m): the number of divisors d of m whose decimal
  representation occurs as a contiguous block of the decimal representation of m.
  `Nat.digits 10` lists the decimal digits from the least significant one, and a block
  of digits is contiguous in a string exactly when it is contiguous in the reversed
  string, so "contained in" is `List.IsInfix` (`<:+:`) of the digit lists.
* `a n` is the smallest positive m with `count m = n`, written as `sInf` of that set.
* The conjecture is stated for every n > 0, as in the entry.
-/

namespace OMA.S_oeis_a155005

/-- A121041(m): number of divisors of m contained in the decimal representation of m. -/
def count (m : ℕ) : ℕ :=
  ((Nat.divisors m).filter (fun d => Nat.digits 10 d <:+: Nat.digits 10 m)).card

/-- A155005(n): smallest number m with exactly n such divisors. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ count m = n}

theorem main : ∀ n : ℕ, 0 < n → a (5 + 5 * n) = 1125 * 10 ^ n := by
  sorry

end OMA.S_oeis_a155005
