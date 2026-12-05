import Mathlib

/-!
# Touchard's identity for the sum of divisors, and the point P on E_n for perfect numbers

Source: https://mathoverflow.net/questions/372258
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question quotes Touchard's recurrence, for `n > 1`,
`n^2 (n-1) = (6 / σ(n)) * Σ_{k=1}^{n-1} (3n^2 - 10k^2) σ(k) σ(n-k)`,
and, for a perfect number `n` (`σ(n) = 2n`), the point `P = (n : n^2 : 1)` of the curve
`E_n : y^2 = x^3 + a_n x^2 - b_n` with `a_n = Σ 9 σ(k)σ(n-k)`, `b_n = Σ 30 k^2 σ(k)σ(n-k)`.

Formalization notes:
* `σ(k)` is the sum of the divisors of `k`. The recurrence is stated multiplied out (no division):
  `n^2 (n-1) σ(n) = 6 Σ_{k=1}^{n-1} (3n^2-10k^2) σ(k) σ(n-k)`, over `ℤ`.
* Formalized: the recurrence for `2 ≤ n ≤ 40` (finite check; verified numerically), and that
  `(x, y) = (n, n^2)` lies on `E_n` for the perfect numbers `n = 6` and `n = 28`.
* NOT formalized: the general recurrence for all `n`, the full "if and only if" conjecture, the
  triviality of the torsion and the infinite order of `P`.
-/

namespace OMA.S_mo_372258

def sig (k : ℕ) : ℤ := ∑ d ∈ Nat.divisors k, (d : ℤ)

def a (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n, 9 * sig k * sig (n - k)

def b (n : ℕ) : ℤ := ∑ k ∈ Finset.Ico 1 n, 30 * (k : ℤ) ^ 2 * sig k * sig (n - k)

theorem main :
    (∀ n : ℕ, 2 ≤ n → n ≤ 40 →
      (n : ℤ) ^ 2 * ((n : ℤ) - 1) * sig n =
        6 * ∑ k ∈ Finset.Ico 1 n, (3 * (n : ℤ) ^ 2 - 10 * (k : ℤ) ^ 2) * sig k * sig (n - k)) ∧
    (∀ n ∈ ({6, 28} : Finset ℕ),
      ((n : ℤ) ^ 2) ^ 2 = (n : ℤ) ^ 3 + (n : ℤ) ^ 2 * a n - b n) := by sorry

end OMA.S_mo_372258
