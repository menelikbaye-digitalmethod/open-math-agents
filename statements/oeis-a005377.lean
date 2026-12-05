import Mathlib

/-!
# A005377: Number of low discrepancy sequences in base 4.

Status: false as stated (counterexample n = 31: aligned with the terms, the g.f. gives 48 for a(31) = 49), kept as
the target of a disproof. The entry itself notes: conjectured by Simon Plouffe in his 1992 dissertation, but is
incorrect.

Source: https://oeis.org/A005377

Formalization of the sequence: the formula of the entry (from Niederreiter's paper, Sean A. Irvine, Jun 07 2016),
which reproduces all listed terms (offset 1, data 0, 0, 0, 0, 1, 2, 3, 4, 5, 6, 8, 10, ...):
N(b,n) = (1/n) * Sum_(d | n) mobius(n/d) * b^d; M(b,n) = Sum_(k=1..n) N(b,k) (so M(b,0) = 0);
r = r(b,n) is the largest r such that M(b,r) <= n (as r ≤ n, Nat.findGreatest with bound n);
a(n) = r * (n - M(4, r)) + Sum_(h=1..r) (h-1) * N(4, h), with b = 4.

Plouffe's g.f.: z^4 * (z^2+1) * (z^4-z^2+1) / (z-1)^2. Read with the offset 1 of the entry (coefficient of z^n
equal to a(n)) it fails already at n = 4. It matches the terms when the coefficient of z^n is a(n+1), and `main`
states it in this strongest form, which first fails at n = 31.
-/

namespace OMA.S_oeis_a005377

open PowerSeries

/-- N(b,n) = (1/n) * Sum_(d | n) mobius(n/d) * b^d. -/
noncomputable def N (b n : ℕ) : ℚ := (1 / n) * ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℚ) * b ^ d

/-- M(b,n) = Sum_(k=1..n) N(b,k). -/
noncomputable def M (b n : ℕ) : ℚ := ∑ k ∈ Finset.Icc 1 n, N b k

/-- r(b,n): the largest r ≤ n with M(b,r) ≤ n. -/
noncomputable def r (b n : ℕ) : ℕ := Nat.findGreatest (fun r => M b r ≤ n) n

/-- a(n) = r * (n - M(4, r)) + Sum_(h=1..r) (h-1) * N(4, h). -/
noncomputable def a (n : ℕ) : ℚ :=
  r 4 n * (n - M 4 (r 4 n)) + ∑ h ∈ Finset.Icc 1 (r 4 n), ((h : ℚ) - 1) * N 4 h

theorem main :
    PowerSeries.mk (fun n => a (n + 1)) = X ^ 4 * (X ^ 2 + 1) * (X ^ 4 - X ^ 2 + 1) * ((X - 1) ^ 2)⁻¹ := by
  sorry

end OMA.S_oeis_a005377
