import Mathlib

/-!
# OEIS A261385: least k with (prime(prime(k))-1)(prime(prime(kn))-1) = prime(p)-1, p prime

Source: https://oeis.org/A261385
Credit: Sudharsan Rajendiran

A261385(n) is the least positive integer `k` such that
`(prime(prime(k)) - 1) * (prime(prime(k n)) - 1) = prime(p) - 1` for some prime `p`.
Zhi-Wei Sun conjectured (in the entry): let `d` be any nonzero integer; then each positive rational
number `r` can be written as `m/n` with positive integers `m, n` such that
`(prime(prime(m)) + d) * (prime(prime(n)) + d) = prime(p) + d` for some prime `p`.
We state this conjecture together with its instance `d = -1`, `r = 1/n` (taking `m = k`, and `k n`
in place of `n`), which says that A261385(n) exists for every `n ≥ 1`.

Conventions: `prime(i)` is `Nat.nth Nat.Prime (i - 1)` (so `prime(1) = 2`); the identities are in `ℤ`.
-/

namespace OMA.S_oeis_a261385

/-- `prime(i)`, the `i`-th prime (offset 1), as a natural number. -/
noncomputable def P (i : ℕ) : ℕ := Nat.nth Nat.Prime (i - 1)

/-- `(prime(prime(m)) + d) * (prime(prime(n)) + d) = prime(p) + d` for some prime `p`. -/
def Good (d : ℤ) (m n : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ ((P (P m) : ℤ) + d) * ((P (P n) : ℤ) + d) = (P p : ℤ) + d

theorem main :
    (∀ d : ℤ, d ≠ 0 → ∀ r : ℚ, 0 < r →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ r = (m : ℚ) / n ∧ Good d m n) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, 1 ≤ k ∧ Good (-1) k (k * n)) := by
  sorry

end OMA.S_oeis_a261385
