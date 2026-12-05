import Mathlib

/-!
# A260256: Numbers m such that tau(m + 2) = tau(m - 2) where tau(k) = A000005(k).

Source: https://oeis.org/A260256
Credit: @quenzburn

Comment of A260256 (Charles R Greathouse IV, Jul 21 2015): *Pinner proves that this sequence is
infinite, and in particular a(n) << n (log n)^7. The correct order is conjectured to be around
n sqrt(log n).*

Reference: C. G. Pinner, Repeated values of the divisor function, Quart. J. Math. Oxford Ser. (2)
48 (1997), 499-502, doi:10.1093/qmath/48.4.499. Pinner proves that for every k >= 1 there are
infinitely many n with d(n) = d(n + k) (zbMATH Zbl 0890.11028). This entry is the case k = 4,
with n = m - 2.

Conventions:
* tau(k) is the number of positive divisors of k (A000005): `(Nat.divisors k).card`.
* A term is an integer m > 2, so that m - 2 is a positive integer and the natural subtraction is
  exact. This matches the programs of the entry (the Magma program starts at m = 3, the PARI
  program tests m > 4; m = 3 and m = 4 are not terms anyway). The first terms are
  5, 8, 9, 12, 15, 21, 24, ...
* `main` states the result attributed to Pinner: the sequence is infinite. The quantitative
  remark a(n) << n (log n)^7 is not part of `main`: the bound x / (log x)^7 for the counting
  function is Heath-Brown's for the shift k = 1, and it could not be checked that Pinner's paper
  states it for the shift 4. The conjectured order n sqrt(log n) is open and not stated here.
-/

namespace OMA.S_oeis_a260256

/-- The number of positive divisors of `k` (A000005). -/
def tau (k : ℕ) : ℕ := (Nat.divisors k).card

/-- `m` is a term of A260256: `m > 2` and `tau (m + 2) = tau (m - 2)`. -/
def IsTerm (m : ℕ) : Prop := 2 < m ∧ tau (m + 2) = tau (m - 2)

/-- Pinner (1997), shift 4: A260256 is infinite. -/
theorem main : {m : ℕ | IsTerm m}.Infinite := by
  sorry

end OMA.S_oeis_a260256
