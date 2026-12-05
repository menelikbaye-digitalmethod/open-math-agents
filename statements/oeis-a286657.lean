import Mathlib

/-!
# OEIS A286657: least m with prime(n) + m prime(k) and m prime(n) + prime(k) both prime

Source: https://oeis.org/A286657
Credit: Sudharsan Rajendiran

A286657 is the triangle read by rows with `T(n,k)` (for `1 ≤ k < n`) the least `m > 0` such that
`prime(n) + m * prime(k)` and `m * prime(n) + prime(k)` are both prime. Rémy Sigrist (May 2017)
notes that, assuming Dickson's conjecture, `T(n,k)` always exists. We state the (unconditional, open)
claim that such an `m` exists for every `1 ≤ k < n`.

Conventions: `prime(n)` is the `n`-th prime with `prime(1) = 2`, i.e. `Nat.nth Nat.Prime (n - 1)`.
`T n k` is defined as an infimum (it is `0` if no such `m` exists); the theorem asserts existence,
so that `T n k` is the genuine least such `m`.
-/

namespace OMA.S_oeis_a286657

/-- The `n`-th prime, 1-indexed: `prime 1 = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A286657 `T(n,k)`: the least `m > 0` with `prime n + m * prime k` and `m * prime n + prime k`
both prime (`0` if there is none). -/
noncomputable def T (n k : ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ (prime n + m * prime k).Prime ∧ (m * prime n + prime k).Prime}

theorem main : ∀ n k : ℕ, 1 ≤ k → k < n →
    ∃ m : ℕ, 0 < m ∧ (prime n + m * prime k).Prime ∧ (m * prime n + prime k).Prime := by
  sorry

end OMA.S_oeis_a286657
