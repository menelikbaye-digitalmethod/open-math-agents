import Mathlib

/-!
# A050931: the terms are the m with Sum_{k|m} mu(k) (-1)^(2k/3) = 0

Source: https://oeis.org/A050931
Credit: @ivillar

Status: open conjecture (Mats Granvik, Jul 06 2024), as listed in the entry.

A050931 (offset 1): numbers having a prime factor congruent to 1 mod 6; data 7, 13, 14, 19, 21,
26, 28, 31, 35, 37, 38, 39, 42, 43, 49, ...

Comment of the entry (Mats Granvik, Jul 06 2024): Conjecture: Numbers m such that
abs(Sum_{k=1..m} [k|m]*A008683(k)*(-1)^(2*k/3)) = 0.

Formalization notes:
* A008683 is the Moebius function (`ArithmeticFunction.moebius`), [k|m] is 1 if k divides m and 0
  otherwise, and (-1)^(2*k/3) is the principal complex power (Mathematica's convention):
  Mathlib's (-1 : ℂ) ^ w is exp (log (-1) * w) with log (-1) = π i, so (-1)^(2k/3) = exp(2πik/3).
* `S m` is the sum, a complex number, and abs is the complex absolute value (the norm on ℂ).
* The conjecture says that the terms of A050931 are exactly the numbers m >= 1 (the offset is 1)
  with abs(S m) = 0: `main` states, for every m >= 1, abs(S m) = 0 if and only if m has a prime
  factor p with p == 1 (mod 6).
-/

namespace OMA.S_oeis_a050931

/-- Sum_{k=1..m} [k|m] * mu(k) * (-1)^(2*k/3), with the principal complex power. -/
noncomputable def S (m : ℕ) : ℂ :=
  ∑ k ∈ Finset.Icc 1 m, (if k ∣ m then (1 : ℂ) else 0) *
    ((ArithmeticFunction.moebius k : ℤ) : ℂ) * (-1 : ℂ) ^ ((2 * (k : ℂ)) / 3)

/-- Granvik's conjecture: for m >= 1, abs(S m) = 0 exactly when m has a prime factor congruent
to 1 mod 6, that is, exactly when m is a term of A050931. -/
theorem main : ∀ m : ℕ, 1 ≤ m → (‖S m‖ = 0 ↔ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ p % 6 = 1) := by
  sorry

end OMA.S_oeis_a050931
