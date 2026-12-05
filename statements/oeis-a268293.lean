import Mathlib

/-!
# A268293: A266489(n)/n is an integer for every n >= 1

Source: https://oeis.org/A268293
Credit: @ivillar

Status: open conjecture (Paul D. Hanna, Feb 08 2016), as listed in the entry.

A268293 (offset 1, Paul D. Hanna, Feb 08 2016): a(n) = A266489(n)/n, for n>=1; data 1, 1, 4, 33,
436, 8183, 204086, ... Comment: Conjectured to consist entirely of integers.

A266489 (offset 0): G.f. A(x) satisfies: [x^n] A( x/A(x)^n ) = 0 for n>1; data 1, 1, 2, 12, 132,
2180, 49098, ... (the formula of A268293 calls this g.f. G(x) = 1 + x*A'(x)).

Formalization notes:
* G is a formal power series over ℚ with g(0) = 1 and g(1) = 1, as in the data of A266489 (the
  defining condition is imposed only for n > 1, so it leaves g(1) free; the data fix g(1) = 1).
  H stands for 1/G(x), given by G * H = 1.
* For n > 1, [x^n] G(x/G(x)^n) is the coefficient of x^n in Sum_{k=0..n} g(k) (x H^n)^k: the
  terms with k > n have order > n, so the finite sum has the same coefficient of x^n as the
  composition.
* These conditions determine G uniquely (for n > 1 the coefficient of x^n is g(n) plus terms in
  g(0), ..., g(n-1)), so the hypotheses say exactly that G is the g.f. of A266489.
* `main` is the conjecture: for every n >= 1, a(n) = g(n)/n (a rational number) is an integer.
-/

namespace OMA.S_oeis_a268293

open PowerSeries

/-- Hanna's conjecture: A268293(n) = A266489(n)/n is an integer for every n >= 1. -/
theorem main :
    ∀ G H : PowerSeries ℚ, G * H = 1 → coeff 0 G = 1 → coeff 1 G = 1 →
      (∀ n : ℕ, 2 ≤ n →
        coeff n (∑ k ∈ Finset.range (n + 1), C (coeff k G) * (X * H ^ n) ^ k) = 0) →
      ∀ n : ℕ, 1 ≤ n → ∃ z : ℤ, coeff n G / (n : ℚ) = z := by
  sorry

end OMA.S_oeis_a268293
