import Mathlib

/-!
# OEIS A364300: supercongruences for [x^n] 1/(1+x) P_n((1-x)/(1+x))^(-2)

Source: https://oeis.org/A364300

A364300 (offset 0, Peter Bala, Jul 2023) is `a(n) = [x^n] 1/(1 + x) * Legendre_P(n, (1 - x)/(1 + x))^(-2)` for `n ≥ 0`. The entry recalls that the Apéry
numbers satisfy the supercongruences 1) `u(n p^r) ≡ u(n p^(r-1)) (mod p^(3r))` and
2) `u(n p^r - 1) ≡ u(n p^(r-1) - 1) (mod p^(3r))` for all primes `p ≥ 5` and all positive integers
`n` and `r`, and conjectures: We conjecture that the present sequence also satisfies the
supercongruences 1) and 2). We state both as a conjunction.

Conventions: everything is computed in `ℚ⟦X⟧`. `Legendre_P(n, t)` is the Legendre polynomial,
written via the standard explicit formula
`P_n(t) = Sum_{k=0..n} binomial(n,k)^2 ((t-1)/2)^(n-k) ((t+1)/2)^k` and evaluated at the power
series `t`. Inverses are power-series inverses (`(1 ± X)` and `P_n(t)` here have constant
coefficient `1`, so they are genuine inverses), and `P_n(t)^(-2)` is the square of the inverse
`P_n(t)⁻¹`. The terms are integers (OEIS data `1, 3, 73, 3747, 329001, ...`), but
`a` is defined with values in `ℚ`; the congruence `u ≡ v (mod p^(3r))` is stated as
`u - v = p^(3r) m` for some integer `m`.
-/

namespace OMA.S_oeis_a364300

open PowerSeries

/-- The Legendre polynomial `P_n` evaluated at a power series `t`:
`Sum_{k=0..n} binomial(n,k)^2 ((t-1)/2)^(n-k) ((t+1)/2)^k`. -/
noncomputable def legP (n : ℕ) (t : ℚ⟦X⟧) : ℚ⟦X⟧ :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k : ℚ) ^ 2) * (C (1 / 2 : ℚ) * (t - 1)) ^ (n - k) * (C (1 / 2 : ℚ) * (t + 1)) ^ k

/-- A364300(n) = a(n) = [x^n] 1/(1 + x) * Legendre_P(n, (1 - x)/(1 + x))^(-2). -/
noncomputable def a (n : ℕ) : ℚ :=
  PowerSeries.coeff n ((1 + X)⁻¹ * ((legP n ((1 - X) * (1 + X)⁻¹))⁻¹) ^ 2)

theorem main :
    ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ n r : ℕ, 1 ≤ n → 1 ≤ r →
      (∃ m : ℤ, a (n * p ^ r) - a (n * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * m) ∧
      (∃ m : ℤ, a (n * p ^ r - 1) - a (n * p ^ (r - 1) - 1) = (p : ℚ) ^ (3 * r) * m) := by
  sorry

end OMA.S_oeis_a364300
