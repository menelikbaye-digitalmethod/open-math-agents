import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A229044: G.f. A(x) satisfies: [x^(n+1)] A(x)^(n^2) = 0 for n>=0.

Paul D. Hanna defines the generating series A(x) by the vanishing of the
coefficient of x^(n+1) in A(x)^(n^2) for every n >= 0. The case n = 0 is
vacuous and leaves a(0) and a(1) free; the entry fixes a(0) = a(1) = 1
(data 1, 1, 0, -1, -6, -78, ...; the PARI program starts from A=[1,1]).
For n >= 1 the condition determines a(n+1) from the earlier coefficients,
because the coefficient of x^(n+1) in A(x)^(n^2) is n^2 * a(n+1) plus a
polynomial in a(0), ..., a(n). The recursion below is the coefficient
algorithm of the entry's PARI program,

  A[k+2] = -polcoeff(Ser(A)^(k^2)/(k^2), k+1)   for k >= 1,

written with n = k + 1: a(n) is minus the coefficient of x^n in the
(n-1)^2-th power of the truncation of A(x) below x^n, divided by (n-1)^2.

The statement is the conjecture in the formula section of the entry:
a(n) is odd iff n+1 is a power of 2 (offset 0, so for all n >= 0).

Source: https://oeis.org/A229044 (OEIS Foundation, CC BY-SA 4.0).
Credit: @timlantin
-/

namespace OMA.S_oeis_a229044

open PowerSeries

noncomputable def a (n : ℕ) : ℤ :=
  if n < 2 then 1 else
    let earlier : PowerSeries ℤ := PowerSeries.mk fun k => if _h : k < n then a k else 0
    Int.ediv (-((earlier ^ ((n - 1) ^ 2)).coeff n)) (((n : ℤ) - 1) ^ 2)
termination_by n

theorem main : ∀ n : ℕ, Odd (a n) ↔ ∃ k : ℕ, n + 1 = 2 ^ k := by
  sorry

end OMA.S_oeis_a229044
