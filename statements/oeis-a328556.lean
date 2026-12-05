import Mathlib

/-!
# OEIS A328556: the coefficients of ∏ (1 - x^(p^k)) vanish exactly 38 times, last at 340

Source: https://oeis.org/A328556 (OEIS Foundation, CC BY-SA 4.0).

Entry: expansion of Product_{p prime, k>=1} (1 - x^(p^k)) (offset 0, data 1, 0, -1, -1, -1, 0,
1, 1, 0, 0, 1, ...). Equivalently, the number of partitions of n into an even number of distinct
prime power parts minus the number with an odd number of such parts (1 excluded).

Conjecture (from the entry): the last zero (38th) occurs at n = 340.

Formalization notes:
* The coefficient of x^n only involves the factors with p^k ≤ n, so `a n` is the coefficient of
  x^n in the finite product of (1 - X^m) over the prime powers m ≤ n (`IsPrimePow`, which
  excludes 1).
* The conjecture is stated in full: a(340) = 0, a(n) ≠ 0 for n > 340, and there are exactly 38
  zeros in total.
-/

namespace OMA.S_oeis_a328556

open Polynomial

/-- A328556(n): the coefficient of x^n in the product of (1 - x^m) over prime powers m ≤ n. -/
noncomputable def a (n : ℕ) : ℤ :=
  (∏ m ∈ (Finset.range (n + 1)).filter IsPrimePow, (1 - X ^ m : ℤ[X])).coeff n

/-- The last zero of A328556 is at n = 340, and it is the 38th. -/
theorem main :
    a 340 = 0 ∧ (∀ n : ℕ, 340 < n → a n ≠ 0) ∧ {n : ℕ | a n = 0}.ncard = 38 := by
  sorry

end OMA.S_oeis_a328556
