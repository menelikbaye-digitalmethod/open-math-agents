import Mathlib

/-!
# OEIS A213507: e.g.f. exp(Sum Catalan(n) x^n/n) avoids certain prime divisors

Source: https://oeis.org/A213507
Credit: Sudharsan Rajendiran

A213507 has e.g.f. `exp( Sum_{n>=1} A000108(n) x^n/n )`, where `A000108(n) = binomial(2n,n)/(n+1)`
are the Catalan numbers (offset 0; data 1, 1, 3, 17, 149, 1809, ...). Paul D. Hanna conjectures
that `a(n)` is not divisible by any of 2, 5, 13, 29, 31, 37, 41, 43, 53, 71, 97. We state: for
every `n`, `a(n)` is an integer not divisible by any of these primes.

Conventions: `L = Sum_{n>=1} Catalan(n) x^n/n` in `ℚ⟦X⟧` (zero constant term), and
`a(n) = n! [x^n] exp(L)`, with the composition written `PowerSeries.subst L (PowerSeries.exp ℚ)`.
-/

namespace OMA.S_oeis_a213507

/-- `L = Sum_{n>=1} Catalan(n) x^n / n`. -/
noncomputable def L : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (catalan n : ℚ) / n

/-- A213507(n) = `n! [x^n] exp(L(x))`. -/
noncomputable def a (n : ℕ) : ℚ :=
  (n.factorial : ℚ) * PowerSeries.coeff n (PowerSeries.subst L (PowerSeries.exp ℚ))

theorem main : ∀ n : ℕ, ∃ z : ℤ, a n = (z : ℚ) ∧
    ∀ p ∈ ({2, 5, 13, 29, 31, 37, 41, 43, 53, 71, 97} : Finset ℤ), ¬ p ∣ z := by
  sorry

end OMA.S_oeis_a213507
