import Mathlib

/-!
# A364178: a(n) = (10n)! (3n)! (n/2)! / ((6n)! (5n)! (3n/2)! n!)

Source: https://oeis.org/A364178
Credit: @marcusbuffett

Here x! = Gamma(x + 1) for real x. The entry records Peter Bala's conjecture that the
supercongruences a(n p^r) == a(n p^(r-1)) (mod p^(3r)) hold for all primes p >= 5 and all
positive integers n and r.

Formalization notes:
* `G n` is the Gamma quotient of the name; the expression is the one of the Formal Conjectures
  file FormalConjectures/OEIS/Auto/364178_4c681d65.lean (Copyright 2026 The Formal Conjectures
  Authors, Apache License 2.0), and `a n` is its nearest natural number, as there.
* `main` asserts both that `G n` is the natural number `a n` (the sequence is integral) and
  Bala's supercongruences, so the congruence is not about a rounded value.
* Controls: a(0..4) = 1, 168, 83980, 48664320, 29966636700 are the values of
  2^n (10n)! (3n)! / ((6n)! (5n)! n! prod_{j=1..n} (n + 2j)), matching the entry.
-/

namespace OMA.S_oeis_a364178

/-- The Gamma quotient `(10n)! (3n)! (n/2)! / ((6n)! (5n)! (3n/2)! n!)`. -/
noncomputable def G (n : ℕ) : ℝ :=
  (Real.Gamma (10 * (n : ℝ) + 1) * Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma ((n : ℝ) / 2 + 1)) /
    (Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (5 * (n : ℝ) + 1) * Real.Gamma (3 * (n : ℝ) / 2 + 1) *
      Real.Gamma ((n : ℝ) + 1))

/-- A364178(n), the nearest natural number to `G n`. -/
noncomputable def a (n : ℕ) : ℕ := (round (G n)).toNat

/-- Integrality, and Bala's supercongruences for primes `p ≥ 5`. -/
theorem main :
    (∀ n : ℕ, G n = (a n : ℝ)) ∧
    ∀ p n r : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364178
