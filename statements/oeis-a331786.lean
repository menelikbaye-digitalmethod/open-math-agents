/-
OEIS A331786:
a(n) is the largest m such that there exists N such that none of S(N), S(N+1), ..., S(N+m-1)
is divisible by n, where S(N) is the sum of digits of N (A007953).
Offset: 1,2.
Data: 0, 2, 2, 6, 8, 8, 12, 14, 8, 18, 38, 38, 78, 98, 98, 138, 158, 98, 198, 398, ...

Conjectures from Colin Barker, Jan 26 2020:
- G.f.: 2*x^2*(1 + 2*x^2 + x^3 + 2*x^5 + x^6 - 3*x^7 + 5*x^8) / ((1 - x)*(1 - 10*x^9)).
- a(n) = a(n-1) + 10*a(n-9) - 10*a(n-10) for n > 10.
-/

import Mathlib

namespace OMA.S_oeis_a331786

/-- Sum of base-10 digits of a natural number (OEIS A007953). -/
def digitSum (k : ℕ) : ℕ := (Nat.digits 10 k).sum

/-- There exists a block of `m` consecutive natural numbers none of whose digit sums
is divisible by `n`. -/
def hasAvoidRun (n m : ℕ) : Prop :=
  ∃ N : ℕ, ∀ i < m, ¬ (n ∣ digitSum (N + i))

/-- OEIS A331786 (with `a 0 = 0` for the generating function): for `n ≥ 1`, `a n` is the
largest `m` such that `m` consecutive integers exist with digit sum never divisible by `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0 else sSup {m : ℕ | hasAvoidRun n m}

/-- Colin Barker's conjectures for OEIS A331786: both the linear recurrence for `n > 10`
and the rational generating function in `PowerSeries ℤ`. -/
theorem main :
    (∀ n > 10, (a n : ℤ) = (a (n - 1) : ℤ) + 10 * (a (n - 9) : ℤ) - 10 * (a (n - 10) : ℤ)) ∧
    (1 - PowerSeries.X) * (1 - 10 * PowerSeries.X ^ 9) * PowerSeries.mk (fun n => (a n : ℤ)) =
      2 * PowerSeries.X ^ 2 *
        (1 + 2 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 5 +
          PowerSeries.X ^ 6 - 3 * PowerSeries.X ^ 7 + 5 * PowerSeries.X ^ 8) := by
  sorry

end OMA.S_oeis_a331786
