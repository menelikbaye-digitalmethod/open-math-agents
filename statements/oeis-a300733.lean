import Mathlib

/-!
# A300733: n divides a(n) for n >= 1

Source: https://oeis.org/A300733
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Mar 11 2018), as listed in the entry.

A300733 (offset 0, Paul D. Hanna, Mar 11 2018): G.f. A(x) satisfies: [x^n] A( x/A(x)^(3*n) ) = 0
for n>=1; data 1, 1, 6, 117, 4108, 212715, 14836482, 1325939874, 147020077944, ...

Comment of the entry: Conjecture: n divides a(n) for n>=1.

Formalization notes:
* The table of the entry (coefficients of A(x/A(x)^(3n))) shows that the condition holds on the
  main diagonal "after the initial terms": its row n = 1 is 1, 1, 3, 69, ..., whose x^1 coefficient
  is a(1) = 1, not 0 (the condition at n = 1 would force a(1) = 0, against the data). So, as the
  table and the data show, A is the power series over ℚ with a(0) = 1, a(1) = 1 and
  [x^n] A(x/A(x)^(3n)) = 0 for every n >= 2. B stands for 1/A(x), given by A * B = 1.
* For n >= 2, [x^n] A(x/A(x)^(3n)) is the coefficient of x^n in Sum_{k=0..n} a(k) (x B^(3n))^k:
  the terms with k > n have order > n.
* These conditions determine A uniquely (the coefficient of x^n is a(n) plus terms in
  a(0), ..., a(n-1)), so the hypotheses say exactly that A is the g.f. of A300733.
* `main` is the conjecture: for every n >= 1, a(n) = n * z for some integer z.
-/

namespace OMA.S_oeis_a300733

open PowerSeries

/-- Hanna's conjecture: n divides a(n) for every n >= 1. -/
theorem main :
    ∀ A B : PowerSeries ℚ, A * B = 1 → coeff 0 A = 1 → coeff 1 A = 1 →
      (∀ n : ℕ, 2 ≤ n →
        coeff n (∑ k ∈ Finset.range (n + 1), C (coeff k A) * (X * B ^ (3 * n)) ^ k) = 0) →
      ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, coeff n A = (n : ℚ) * z := by
  sorry

end OMA.S_oeis_a300733
