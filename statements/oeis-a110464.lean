import Mathlib

/-!
# OEIS A110464: Oddly colossally abundant numbers

Source: https://oeis.org/A110464
Credit: Sudharsan Rajendiran

The colossally abundant numbers (A004490) are the integers `m > 1` for which there is an exponent
`ε > 0` with `σ(m)/m^(1+ε) ≥ σ(k)/k^(1+ε)` for all `k > 1`. Oddly colossally abundant numbers
(A110464) are defined similarly, except that only odd primes are allowed in the factorization. The
entry states the conjecture that the ratio of consecutive oddly colossally abundant numbers is always
a prime number (these primes are A110465). We state: whenever `m < m'` are oddly colossally abundant
with none strictly between them, `m' = p * m` for some prime `p`.

Conventions: an oddly colossally abundant number is an odd `m > 1` for which there is `ε > 0` with
`σ(m)/m^(1+ε) ≥ σ(k)/k^(1+ε)` for all odd `k > 1` (real powers). This reproduces the listed terms
`3, 15, 45, ..., 5019589575` (checked numerically by the exponent formula for the maximizers, and by
direct comparison for the first terms).
-/

namespace OMA.S_oeis_a110464

/-- `m` is an oddly colossally abundant number. -/
def OddlyCA (m : ℕ) : Prop :=
  Odd m ∧ 1 < m ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ k : ℕ, Odd k → 1 < k →
    (ArithmeticFunction.sigma 1 k : ℝ) / (k : ℝ) ^ (1 + ε) ≤
      (ArithmeticFunction.sigma 1 m : ℝ) / (m : ℝ) ^ (1 + ε)

theorem main : ∀ m m' : ℕ, OddlyCA m → OddlyCA m' → m < m' →
    (∀ j : ℕ, m < j → j < m' → ¬ OddlyCA j) → ∃ p : ℕ, p.Prime ∧ m' = p * m := by
  sorry

end OMA.S_oeis_a110464
