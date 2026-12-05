import Mathlib

/-!
# A226264: Barker's closed form, recurrence and generating function

Source: https://oeis.org/A226264
Credit: @ivillar

Status: open conjecture (Colin Barker, Jun 14 2017).

A226264 (offset 1): number of additive Z_2 Z_8 codes of a certain type, N_{2x8}(r+1, 2; r, 1, 1, 0) for r >= 1
(Siap-Aydogdu, Table 1); data 36, 84, 180, 372, 756, 1524, 3060, 6132, 12276, 24564, 49140, 98292, 196596.

Conjectures (Colin Barker, Jun 14 2017):
G.f.: 12*x*(3 - 2*x) / ((1 - x)*(1 - 2*x)).
a(n) = 12*(2^(1+n) - 1) for n>0.
a(n) = 3*a(n-1) - 2*a(n-2) for n>2.

Formalization: the entry computes its terms by the counting formula of its Mathematica program (Jean-François
Alcover, Sep 01 2018), which is used as the definition here:
a(n) = 2*(6*(2^(n+3))^n*QP(2^(-n-1), 2, n)) / ((2^(n+2))^n*QP(2^(-n), 2, n)), where
QP(a, q, n) = Product_{k=0..n-1} (1 - a*q^k) is the q-Pochhammer symbol QPochhammer[a, q, n]; the value is
computed in ℚ. `main` has three parts: the closed form for n >= 1, the recurrence for n >= 3, and the generating
function, stated as the identity (Sum_{n>=1} a(n) x^n) * ((1 - x)*(1 - 2*x)) = 12*x*(3 - 2*x) of formal power
series over ℚ (the constant coefficient of the series on the left is 0).
-/

namespace OMA.S_oeis_a226264

/-- The q-Pochhammer symbol QP(a, q, n) = Product_{k=0..n-1} (1 - a*q^k). -/
def QP (a q : ℚ) (n : ℕ) : ℚ := ∏ k ∈ Finset.range n, (1 - a * q ^ k)

/-- A226264 by the formula of the Mathematica program of the entry. -/
def a (n : ℕ) : ℚ :=
  2 * (6 * ((2 : ℚ) ^ (n + 3)) ^ n * QP ((2 : ℚ) ^ (-((n : ℤ) + 1))) 2 n) /
    (((2 : ℚ) ^ (n + 2)) ^ n * QP ((2 : ℚ) ^ (-(n : ℤ))) 2 n)

open PowerSeries in
/-- Barker's closed form (n >= 1), recurrence (n >= 3) and generating function for A226264. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n = 12 * (2 ^ (1 + n) - 1)) ∧
    (∀ n : ℕ, 3 ≤ n → a n = 3 * a (n - 1) - 2 * a (n - 2)) ∧
    (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * ((1 - X) * (1 - 2 * X)) =
      (12 * X * (3 - 2 * X) : ℚ⟦X⟧)) := by
  sorry

end OMA.S_oeis_a226264
