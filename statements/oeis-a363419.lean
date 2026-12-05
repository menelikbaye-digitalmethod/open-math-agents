import Mathlib

/-!
# OEIS A363419: T(n,k) = (1/n) [x^k] 1/((1 - x)(1 - x^2))^(n k)

Source: https://oeis.org/A363419
Credit: Sudharsan Rajendiran

A363419 is the square array `T(n,k) = (1/n) * [x^k] 1/((1 - x)*(1 - x^2))^(n*k)` for `n, k >= 1`.
Peter Bala conjectured (2023) that each row satisfies the supercongruences
`T(n, m*p^r) == T(n, m*p^(r-1)) (mod p^(3*r))` for all primes `p >= 5` and positive integers `m`, `r`.

Conventions: `T n k` is defined in `ℚ` via the power series inverse in `ℚ⟦X⟧` (the entries are
integers, but this is not needed for the statement). The congruence modulo `p^(3r)` is stated as:
the difference equals `p^(3r)` times an integer. We state it for rows `n >= 1` (the table proper).
-/

namespace OMA.S_oeis_a363419

open PowerSeries

/-- `T(n,k) = (1/n) * [x^k] ((1 - x)(1 - x^2))^(-n k)`, as a rational number. -/
noncomputable def T (n k : ℕ) : ℚ :=
  (1 / (n : ℚ)) * coeff k ((((1 : ℚ⟦X⟧) - X) * (1 - X ^ 2))⁻¹ ^ (n * k))

theorem main :
    ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ m : ℕ, 1 ≤ m → ∀ r : ℕ, 1 ≤ r →
      ∃ z : ℤ, T n (m * p ^ r) - T n (m * p ^ (r - 1)) = (p : ℚ) ^ (3 * r) * z := by
  sorry

end OMA.S_oeis_a363419
