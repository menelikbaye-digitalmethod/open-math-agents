import Mathlib

/-!
# A002003: Peter Bala's conjecture of Mar 13 2020

A002003 (offset 0): a(n) = 2 * Sum_{k=0..n-1} binomial(n-1, k) * binomial(n+k, k),
so a(0) = 0, a(1) = 2, a(2) = 8, a(3) = 38, a(4) = 192.

Conjecture (Peter Bala, Mar 13 2020): for n >= 1,
a(n) = -[x^n] (1 - F(x))^n, where F(x) = 2*x + 6*x^2 + 34*x^3 + 238*x^4 + ... is the o.g.f.
of A108424. Equivalently, a(n) = -[x^n] G(x)^(-n), where G(x) = 1 + 2*x + 10*x^2 + 66*x^3 + ...
is the o.g.f. of A027307.

Source: https://oeis.org/A002003
Credit: @sntntHb

Formalization conventions.
* The power series are over the rationals.
* G is the o.g.f. of A027307, characterized (as in the OEIS entries A027307 and A108424) as the
  formal power series with G = 1 + x*G^2 + x*G^3. The statement asserts that such a series
  exists, and the conjecture is stated for every series satisfying the equation (it is unique).
* F is the o.g.f. of A108424, which the OEIS gives as F = x*G + x*G^2 for this G.
* G(x)^(-n) is the n-th power of the inverse series G⁻¹ (G has constant term 1).
* Both forms of the conjecture are stated, for every n >= 1.
-/

namespace OMA.S_oeis_a002003

open PowerSeries

/-- A002003: a(n) = 2 * Sum_{k=0..n-1} binomial(n-1, k) * binomial(n+k, k). -/
def a (n : ℕ) : ℕ :=
  2 * ∑ k ∈ Finset.range n, Nat.choose (n - 1) k * Nat.choose (n + k) k

theorem main :
    (∃ G : PowerSeries ℚ, G = 1 + X * G ^ 2 + X * G ^ 3) ∧
    ∀ G F : PowerSeries ℚ, G = 1 + X * G ^ 2 + X * G ^ 3 → F = X * G + X * G ^ 2 →
      ∀ n : ℕ, 1 ≤ n →
        (a n : ℚ) = -coeff n ((1 - F) ^ n) ∧ (a n : ℚ) = -coeff n (G⁻¹ ^ n) := by
  sorry

end OMA.S_oeis_a002003
