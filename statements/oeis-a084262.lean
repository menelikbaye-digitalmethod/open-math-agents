import Mathlib

/-!
# A084262: Gladkovskii's continued fraction for the binomial transform of double factorials

Source: https://oeis.org/A084262
Credit: @ivillar

Status: open conjecture (Sergei N. Gladkovskii, Nov 13 2013).

A084262 (offset 0): binomial transform of double factorials, a(n) = Sum_{k=0..n} C(n, k)*(2k-1)!!
(the double factorials 1, 1, 3, 15, 105, ... of A001147, as the formula a(n) = Sum_{k=0..n}
C(n, k)*(2*k)!/(k!*2^k) in the entry and the data confirm); data 1, 2, 6, 28, 188, 1656, 17992, ...

Conjecture (Sergei N. Gladkovskii, Nov 13 2013): G.f.: T(0)/(1-x), where
T(k) = 1 - x*(k+1)/(x*(k+1) - (1-x)/T(k+1)) (continued fraction).

Formalization notes:
* (2k-1)!! is `Nat.doubleFactorial (2 * k - 1)`; for k = 0 this is 0!! = 1, the empty product.
* The continued fraction is given by its tails, formal power series over ℚ, one per division:
  W k = (1-x)/T(k+1), Z k = x*(k+1)/(x*(k+1) - W k) and T k = 1 - Z k, each division a/b being encoded
  as the equation (a/b)*b = a. This system determines T, W, Z uniquely.
* The g.f. identity A(x) = T(0)/(1-x) is stated after multiplying by 1-x.
-/

namespace OMA.S_oeis_a084262

open PowerSeries

/-- A084262: the binomial transform of the double factorials (2k-1)!!. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (n + 1), n.choose k * Nat.doubleFactorial (2 * k - 1)

/-- Gladkovskii's continued fraction for A084262. -/
theorem main : ∀ T W Z : ℕ → ℚ⟦X⟧,
    (∀ k : ℕ, W k * T (k + 1) = 1 - X) →
    (∀ k : ℕ, Z k * (C ((k : ℚ) + 1) * X - W k) = C ((k : ℚ) + 1) * X) →
    (∀ k : ℕ, T k = 1 - Z k) →
    (1 - X) * PowerSeries.mk (fun n => (a n : ℚ)) = T 0 := by
  sorry

end OMA.S_oeis_a084262
