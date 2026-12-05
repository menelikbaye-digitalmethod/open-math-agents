import Mathlib.RingTheory.PowerSeries.Basic

/-!
# A193237: a(5n+4) == 0 (mod 5) and a(7n+5) == 0 (mod 7)

Source: https://oeis.org/A193237
Credit: @ivillar

Status: open conjecture (Peter Bala, Feb 26 2021), as listed in the entry.

A193237 (offset 0, Paul D. Hanna, Jul 18 2011): expansion of g.f.
( Sum_{n>=0} (2*n+1)*3^n*(-x)^(n*(n+1)/2) )^(-1/3); data 1, 3, 18, 141, 1125, 9261, 78255, ...

Formula section of the entry: Conjectures: a(5*n+4) == 0 (mod 5) and a(7*n+5) == 0 (mod 7) (both
checked up to n = 200). - Peter Bala, Feb 26 2021

Formalization notes:
* S is the power series Sum_{n>=0} (2n+1) 3^n (-x)^(n(n+1)/2) over ℤ: its coefficient of x^m is
  (2n+1) 3^n (-1)^m when m = n(n+1)/2 (at most one n, and n <= m), and 0 otherwise; (-x)^T is
  (-1)^T x^T.
* A = S^(-1/3) is the power series over ℤ with constant term 1 and A^3 * S = 1 (S has constant
  term 1; a cube root with constant term 1 is unique in characteristic 0, and the data are
  integers).
* `main` is the conjecture: for every n >= 0, 5 divides a(5n+4) and 7 divides a(7n+5).
-/

namespace OMA.S_oeis_a193237

/-- Peter Bala's conjectured congruences. -/
theorem main :
    ∀ (A S : PowerSeries ℤ),
      PowerSeries.constantCoeff A = 1 →
      (∀ m : ℕ, PowerSeries.coeff m S =
        ∑ n ∈ Finset.range (m + 1),
          if n * (n + 1) / 2 = m then
            ((2 * n + 1 : ℕ) : ℤ) * ((3 : ℤ) ^ n * (-1 : ℤ) ^ (n * (n + 1) / 2)) else 0) →
      A ^ 3 * S = 1 →
      ∀ n : ℕ, (5 : ℤ) ∣ PowerSeries.coeff (5 * n + 4) A ∧
               (7 : ℤ) ∣ PowerSeries.coeff (7 * n + 5) A := by
  sorry

end OMA.S_oeis_a193237
