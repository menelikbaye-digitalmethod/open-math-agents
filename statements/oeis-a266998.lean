import Mathlib

/-!
# A266998: Number of iterations of the map 'n -> sum of the triangular numbers whose indices are the digits of n' needed to reach 1.

Source: https://oeis.org/A266998
Credit: @xor2k

Ivan N. Ianakiev (Jan 10 2016), in the comment section of A266998:
  Conjecture: 1 is reachable for every n. Verified for n up to 10^6.
(The second sentence is a verification report, not a claim. A later comment of the same author
reads 'Proof: For every n > 59, A267238(n) < n.')

Conventions:
* The underlying map is A267238 (offset 1), by its own definition: `f n` is the sum of
  d*(d+1)/2 over the decimal digits d of n (the triangular numbers whose indices are the digits
  of n), as in the Maple, Mathematica and PARI programs of A267238.
* '1 is reachable' from n means that iterating f from n arrives at 1 after some number k ≥ 0 of
  steps: ∃ k, f^[k] n = 1 (k = 0 for n = 1, in agreement with a(1) = 0).
* 'every n' is every n ≥ 1, the offset of A266998 and A267238 (from 0 the map stays at 0).
* A266998 (offset 1): `a n` is the least number k of iterations with f^[k] n = 1, as in the
  programs of the entry (iterate while the value is not 1 and count the steps). It is written as
  an infimum, which is 0 by convention if 1 were never reached; the conjecture says exactly that
  this convention is never used. `a` is defined for the record only and does not occur in `main`.

Numerical check: a Python copy of the definitions gives
  f: 1, 3, 6, 10, 15, 21, 28, 36, 45, 1, 2, 4, 7, 11, 16, 22, 29, 37, 46, 3, 4, 6, 9, 13, 18, ...
  a: 0, 6, 5, 2, 8, 4, 10, 14, 12, 1, 7, 3, 11, 8, 7, 6, 15, 9, 13, 6, 3, 5, 13, 12, 10, ...
compared with DATA: identical for all 89 terms of A267238 and all 70 terms of A266998.
-/

namespace OMA.S_oeis_a266998

/-- A267238: the sum of the triangular numbers whose indices are the decimal digits of n. -/
def f (n : ℕ) : ℕ := ((Nat.digits 10 n).map (fun d => d * (d + 1) / 2)).sum

/-- A266998 (offset 1): the number of iterations of f needed to reach 1 from n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k : ℕ | f^[k] n = 1}

/-- Ianakiev's conjecture: 1 is reachable from every n ≥ 1 (so that a(n) is well defined). -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, f^[k] n = 1 := by
  sorry

end OMA.S_oeis_a266998
