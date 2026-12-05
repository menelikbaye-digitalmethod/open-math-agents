import Mathlib

/-!
# A364175: a(n) = (6n)! (2n/3)! / ((3n)! (2n)! (5n/3)!)

Source: https://oeis.org/A364175
Credit: @marcusbuffett

Here x! = Gamma(x + 1) for real x. The entry says the sequence is only conjecturally an integer
sequence (the integrality conjecture has since been proved, see the entry's links) and records
Peter Bala's conjecture: the supercongruences a(n p^r) == a(n p^(r-1)) (mod p^(3r)) hold for all
primes p >= 5 and all positive integers n and r.

Formalization notes:
* `G n` is the Gamma quotient of the name; the expression is the one of the Formal Conjectures
  file FormalConjectures/OEIS/Auto/364175_1518df7a.lean (Copyright 2026 The Formal Conjectures
  Authors, Apache License 2.0), and `a n` is its nearest natural number, as there.
* `main` asserts both the integrality (`G n` equals the natural number `a n`) and Bala's
  supercongruences, so the congruence is not about a rounded value.
* Controls: a(0..4) = 1, 36, 3564, 408408, 49697388 are the values of
  3^n (6n)! / ((3n)! (2n)! prod_{j=1..n} (2n + 3j)), matching the entry.
-/

namespace OMA.S_oeis_a364175

/-- The Gamma quotient `(6n)! (2n/3)! / ((3n)! (2n)! (5n/3)!)`. -/
noncomputable def G (n : ℕ) : ℝ :=
  (Real.Gamma (6 * (n : ℝ) + 1) * Real.Gamma (2 / 3 * (n : ℝ) + 1)) /
    (Real.Gamma (3 * (n : ℝ) + 1) * Real.Gamma (2 * (n : ℝ) + 1) * Real.Gamma (5 / 3 * (n : ℝ) + 1))

/-- A364175(n), the nearest natural number to `G n`. -/
noncomputable def a (n : ℕ) : ℕ := (round (G n)).toNat

/-- Integrality, and Bala's supercongruences for primes `p ≥ 5`. -/
theorem main :
    (∀ n : ℕ, G n = (a n : ℝ)) ∧
    ∀ p n r : ℕ, p.Prime → 5 ≤ p → 0 < n → 0 < r →
      a (n * p ^ r) ≡ a (n * p ^ (r - 1)) [MOD p ^ (3 * r)] := by
  sorry

end OMA.S_oeis_a364175
