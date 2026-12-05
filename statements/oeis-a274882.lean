import Mathlib

/-!
# A274882: largest coefficient of the q-Catalan polynomial

Source: https://oeis.org/A274882

Credit: @max-otc

Claim: a(n), the largest coefficient of q-binomial(2n, n) / q-binomial(n+1, 1), satisfies
a(n) ~ sqrt(3) * 2^(2n) / (Pi * n^3) as n tends to infinity.
Conventions: offset 0. The Gaussian binomial is defined by the q-Pascal recurrence over ℤ[X].
The division by [n+1]_q = 1 + X + ... + X^n is exact, so divByMonic gives the quotient.
Coefficients are nonnegative, so toNat is harmless.
-/

namespace OMA.S_oeis_a274882

open Polynomial

/-- Gaussian binomial coefficient [m choose k]_q over ℤ[X], via the q-Pascal recurrence. -/
noncomputable def qb : ℕ → ℕ → ℤ[X]
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 1
  | m + 1, k + 1 => qb m k + X ^ (k + 1) * qb m (k + 1)

/-- The q-Catalan polynomial: [2n choose n]_q divided by [n+1]_q = 1 + X + ... + X^n. -/
noncomputable def qCat (n : ℕ) : ℤ[X] :=
  qb (2 * n) n /ₘ (∑ i ∈ Finset.range (n + 1), (X : ℤ[X]) ^ i)

/-- a(n): the largest coefficient of the q-Catalan polynomial. -/
noncomputable def a (n : ℕ) : ℕ :=
  (qCat n).support.sup (fun i => ((qCat n).coeff i).toNat)

theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => Real.sqrt 3 * (2 : ℝ) ^ (2 * n) / (Real.pi * (n : ℝ) ^ 3)) := by
  sorry

end OMA.S_oeis_a274882
