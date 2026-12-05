import Mathlib

/-!
# A292394: a(n) is divisible by n^2 for n >= 1

Source: https://oeis.org/A292394
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Sep 15 2017), as listed in the entry.

A292394 (offset 0, Paul D. Hanna, Sep 15 2017): G.f. A(x) satisfies: [x^n] A( x/A(x)^(n^2) ) = 0
for n>1; data 1, 1, 4, 63, 2160, 138025, 15073596, 2572772048, 642195593408, ...

Comment of the entry: a(n) is divisible by n^2 for n>=1 (conjecture): A292395(n) = a(n)/n^2.

Formalization notes:
* A is a formal power series over ℚ with a(0) = 1 and a(1) = 1, as in the data (the defining
  condition is imposed only for n > 1, so it leaves a(1) free; the data fix a(1) = 1). B stands for
  1/A(x), given by A * B = 1.
* For n > 1, [x^n] A(x/A(x)^(n^2)) is the coefficient of x^n in
  Sum_{k=0..n} a(k) (x B^(n^2))^k: the terms with k > n have order > n, so the finite sum has the
  same coefficient of x^n as the composition.
* These conditions determine A uniquely (for n > 1 the coefficient of x^n is a(n) plus terms in
  a(0), ..., a(n-1)), so the hypotheses say exactly that A is the g.f. of A292394.
* `main` is the conjecture: for every n >= 1, a(n) = n^2 * z for some integer z.
-/

namespace OMA.S_oeis_a292394

open PowerSeries

/-- Hanna's conjecture: for every n >= 1, a(n) is an integer multiple of n^2. -/
theorem main :
    ∀ A B : PowerSeries ℚ, A * B = 1 → coeff 0 A = 1 → coeff 1 A = 1 →
      (∀ n : ℕ, 2 ≤ n →
        coeff n (∑ k ∈ Finset.range (n + 1), C (coeff k A) * (X * B ^ (n ^ 2)) ^ k) = 0) →
      ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, coeff n A = (n : ℚ) ^ 2 * z := by
  sorry

end OMA.S_oeis_a292394
