import Mathlib

/-!
# A088966: Gladkovskii's continued fraction, false as stated

Source: https://oeis.org/A088966
Credit: @ivillar

Status: false as stated (counterexample: 4374 is a term, with m = 35, but the continued fraction
equals 2/(1-2*x) + 1/(1-4*x), whose coefficients 4^n + 2^(n+1) never equal 4374), kept as the target of a
disproof.

A088966 (offset 1): numbers k such that A007947(k) = A007947(m+1) and A007947(m) = A007947(k+1), where
k > m; data 3, 8, 24, 80, 288, 1088, 4224, 4374, 16640, 66048, ...

Conjecture (Sergei N. Gladkovskii, Apr 10 2013): G.f.: Q(0)/x - 1/x where
Q(k) = 1 + 2^k*x/(1 - 2*x/(2*x + 2^k*x/Q(k+1))) (continued fraction).

Formalization notes:
* A007947(n) is the squarefree kernel of n, the product of the distinct primes dividing n (`rad`).
* `P k` says that some m with 1 <= m < k has rad(k) = rad(m+1) and rad(m) = rad(k+1), and
  a(n) = `Nat.nth P (n - 1)` is the n-th such k (offset 1).
* The continued fraction is given by its tails, one formal power series over ℚ per division:
  R k = 1/Q(k+1), C k = 2*x/(2*x + 2^k*x*R k), E k = 2^k*x/(1 - C k) and Q k = 1 + E k, each division
  a/b being encoded as the equation (a/b)*b = a. This system determines Q, R, C, E uniquely.
* The expansion Q(0)/x - 1/x = 3 + 8*x + 24*x^2 + ... lists the terms from x^0 on, so the conjecture is
  read as x * (sum_{n>=0} a(n+1)*x^n) = Q(0) - 1 (with the strict convention sum_{n>=1} a(n)*x^n it
  would already fail at x^0). `main` asserts that this fails.
-/

namespace OMA.S_oeis_a088966

open PowerSeries

/-- A007947: the squarefree kernel of `n`, the product of the distinct primes dividing `n`. -/
def rad (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

/-- The defining property of A088966. -/
def P (k : ℕ) : Prop := ∃ m, m < k ∧ 1 ≤ m ∧ rad k = rad (m + 1) ∧ rad m = rad (k + 1)

/-- A088966 (offset 1): the `n`-th number `k` with property `P`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth P (n - 1)

/-- Gladkovskii's continued fraction is not the generating function of A088966. -/
theorem main : ¬ ∀ Q R C E : ℕ → ℚ⟦X⟧,
    (∀ k, R k * Q (k + 1) = 1) →
    (∀ k, C k * (2 * X + 2 ^ k * X * R k) = 2 * X) →
    (∀ k, E k * (1 - C k) = 2 ^ k * X) →
    (∀ k, Q k = 1 + E k) →
    X * PowerSeries.mk (fun n => (a (n + 1) : ℚ)) = Q 0 - 1 := by
  sorry

end OMA.S_oeis_a088966
