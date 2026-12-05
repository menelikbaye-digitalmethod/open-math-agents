import Mathlib

/-!
# OEIS A350545: least k such that the continued fraction of sqrt(k) has period prime(n)

Source: https://oeis.org/A350545
Credit: @max-otc

Claim: every term a(n) is prime, except a(4) = 58 and a(9) = 586. Equivalently, a(n) is prime for all n ≥ 1 with n ≠ 4 and n ≠ 9.
Conventions: offset 1, prime(n) is Nat.nth Nat.Prime (n-1). The period of sqrt(k) for non-square k is computed with the standard (m, d) recurrence, and it is the least p > 0 with d_p = 1. Only non-square k are considered.
Not stated here: the explicit values a(4) = 58 and a(9) = 586 are not asserted.
-/

namespace OMA.S_oeis_a350545

/-- The (m_i, d_i) state of the standard continued fraction algorithm for sqrt k. -/
def cfState (k : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 1)
  | i + 1 =>
    let s := cfState k i
    let a := (Nat.sqrt k + s.1) / s.2
    let m := s.2 * a - s.1
    (m, (k - m * m) / s.2)

/-- Period length of the continued fraction of sqrt k (k non-square): least p > 0 with d_p = 1. -/
noncomputable def period (k : ℕ) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ (cfState k p).2 = 1}

/-- a(n): least non-square k whose sqrt has continued fraction period prime(n). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ¬ IsSquare k ∧ period k = Nat.nth Nat.Prime (n - 1)}

theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 4 → n ≠ 9 → Nat.Prime (a n) := by
  sorry

end OMA.S_oeis_a350545
