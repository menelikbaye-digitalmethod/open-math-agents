import Mathlib

/-!
# A182818: G.f.: exp( Sum_{n>=1} sigma(2n)*x^n/n ).

Source: https://oeis.org/A182818
Credit: @xor2k

Joerg Arndt (Dec 05 2010), in the formula section of A182818:
  Conjecture: exp( Sum_{n>=1} sigma(s*n)*x^n/n ) == Product_{d|s} eta(x^d)^(-moebius(d)*sigma(s/d)).
This single sentence is the whole conjecture of the row; `main` states exactly it, for every
positive integer s. (The case s = 2 is the formula A(x) = E(x^2)/E(x)^3 of the same entry.)

Entry A182818 (offset 0), NAME: G.f.: exp( Sum_{n>=1} sigma(2n)*x^n/n ).

Conventions and reading choices (review flags):
* sigma = sum of divisors (`ArithmeticFunction.sigma 1`), moebius = `ArithmeticFunction.moebius`.
* `A s` is the formal power series over ℚ obtained by substituting
  L = Sum_{n>=1} sigma(s*n) x^n/n into the exponential series (`PowerSeries.exp`,
  `PowerSeries.subst`); the constant coefficient of L is 0 (in Lean sigma(0)/0 = 0).
* REVIEW FLAG: eta(x) is read, as in the PARI programs of the entry (Vec(eta(x^2)/eta(x)^3)) and
  in Arndt's formula E(x) = Product_{n>=1} (1 - x^n), as the q-series Product_{n>=1} (1 - x^n)
  without the factor x^(1/24). (With that factor the right side would carry the total power
  x^(-1/24), since Sum_{d|s} d*moebius(d)*sigma(s/d) = 1, so it could not equal the left side.)
* `etaAt d` is eta(x^d) = Product_{k>=1} (1 - x^(d*k)) as a formal power series over ℚ: its
  coefficient of x^n is the coefficient of x^n in the finite product over 1 <= k <= n.
  REVIEW FLAG: for d >= 1 the factors with k > n are congruent to 1 modulo x^(n+1), so they do
  not change the coefficient of x^n; the truncation of the infinite product is done by hand.
* Integer powers: `zpowPS F e` is F^e for e >= 0 and (F⁻¹)^(-e) for e < 0, with the inverse in
  ℚ[[x]] (eta(x^d) has constant term 1, so it is invertible).
* `main`: for every s >= 1, A s = Product over the divisors d of s of etaAt d to the integer power
  -moebius(d)*sigma(s/d), an identity in ℚ[[x]].

Numerical check: a Python copy of these definitions (exact rationals; exp via the recurrence
n*a(n) = Sum_{k=1..n} sigma(s*k)*a(n-k), the products and inverses truncated at x^40) gives for
s = 2: 1, 3, 8, 19, 41, 83, 161, 299, 538, 942, 1610, 2694, 4427, 7153, 11387, 17884, 27741,
42543, 64565, 97034, ... (compared with DATA: identical for all 35 terms), and both sides of the
conjecture agree up to x^40 for every s = 1..12.
-/

namespace OMA.S_oeis_a182818

open PowerSeries

/-- exp( Sum_{n>=1} sigma(s*n)*x^n/n ) as a formal power series over ℚ. -/
noncomputable def A (s : ℕ) : PowerSeries ℚ :=
  (PowerSeries.exp ℚ).subst
    (PowerSeries.mk fun n => (ArithmeticFunction.sigma 1 (s * n) : ℚ) / n)

/-- eta(x^d) = Product_{k>=1} (1 - x^(d*k)); only the factors with k <= n contribute to the
coefficient of x^n. -/
noncomputable def etaAt (d : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    PowerSeries.coeff n (∏ k ∈ Finset.Icc 1 n, (1 - PowerSeries.X ^ (d * k) : PowerSeries ℚ))

/-- The integer power F^e in ℚ[[x]], with F⁻¹ for negative exponents. -/
noncomputable def zpowPS (F : PowerSeries ℚ) (e : ℤ) : PowerSeries ℚ :=
  if 0 ≤ e then F ^ e.toNat else F⁻¹ ^ (-e).toNat

/-- Arndt's conjecture: exp( Sum_{n>=1} sigma(s*n)*x^n/n ) equals
Product_{d|s} eta(x^d)^(-moebius(d)*sigma(s/d)) for every s >= 1. -/
theorem main : ∀ s : ℕ, 1 ≤ s →
    A s = ∏ d ∈ s.divisors,
      zpowPS (etaAt d) (-(ArithmeticFunction.moebius d) * (ArithmeticFunction.sigma 1 (s / d) : ℤ)) := by
  sorry

end OMA.S_oeis_a182818
