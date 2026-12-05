import Mathlib

/-!
# A134543: Triangle read by rows: T(n,k) = Sum_{i=k..n} (i+1-k)*A134541(n,i)

Source: https://oeis.org/A134543
Related: https://oeis.org/A134541 (T(n,k) = A002321(floor(n/k))),
https://oeis.org/A002321 (Mertens's function), https://oeis.org/A000217 (triangular numbers).
Author of the entry: Gary W. Adamson, Oct 31 2007 (new name by Andrew Howroyd, Sep 20 2025).

Conjecture (from the entry): "Conjecture: row terms starting from the right tend to the
triangular series."

Formalization notes.
* Offset 1: rows n ≥ 1, columns 1 ≤ k ≤ n. `mertens m` is A002321(m) = Sum_{i=1..m} mu(i),
  and A134541(n,i) = mertens (n / i) with truncating division (floor(n/i)), so
  `T n k = Sum_{i=k..n} (i+1-k) * mertens (n / i)`, exactly the %N line and the PARI program.
* Reading row n from the right, its (j+1)-st term is T(n, n-j). The examples show these
  reversed rows approaching 1, 3, 6, 10, 15, ..., the triangular numbers (j+1)(j+2)/2,
  j = 0, 1, 2, ... The conjecture is read as: for each fixed j, T(n, n-j) tends to
  (j+1)(j+2)/2 as n → ∞ (stated as a limit of real numbers).
-/

namespace OMA.S_oeis_a134543

/-- A002321: Mertens's function. -/
def mertens (m : ℕ) : ℤ := ∑ i ∈ Finset.Icc 1 m, ArithmeticFunction.moebius i

/-- A134543(n,k) = Sum_{i=k..n} (i+1-k) * A002321(floor(n/i)). -/
def T (n k : ℕ) : ℤ := ∑ i ∈ Finset.Icc k n, ((i : ℤ) + 1 - k) * mertens (n / i)

theorem main : ∀ j : ℕ, Filter.Tendsto (fun n : ℕ => (T n (n - j) : ℝ)) Filter.atTop
    (nhds (((j : ℝ) + 1) * ((j : ℝ) + 2) / 2)) := by
  sorry

end OMA.S_oeis_a134543
