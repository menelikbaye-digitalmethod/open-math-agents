import Mathlib

/-!
# OEIS A161460: numbers uniquely identified by (d(k), d(k+1))

Source: https://oeis.org/A161460
Credit: Sudharsan Rajendiran

A161460 lists the positive integers `k` such that there is no `m` different from `k` where both
`d(k) = d(m)` and `d(k+1) = d(m+1)`, where `d(k)` is the number of positive divisors of `k`.
Jon E. Schoenfield conjectures (Aug 2019) that 2 is the only term that is neither a square nor
1 less than a square. We state: every term `k` is 2, a square, or 1 less than a square.

Conventions: `m` ranges over the positive integers; `d k = (Nat.divisors k).card`.
-/

namespace OMA.S_oeis_a161460

/-- `k` is in A161460: no positive `m ≠ k` has `d(m) = d(k)` and `d(m+1) = d(k+1)`. -/
def InSeq (k : ℕ) : Prop :=
  0 < k ∧ ∀ m : ℕ, 0 < m → m ≠ k →
    ¬ ((Nat.divisors m).card = (Nat.divisors k).card ∧
      (Nat.divisors (m + 1)).card = (Nat.divisors (k + 1)).card)

theorem main : ∀ k : ℕ, InSeq k → k = 2 ∨ IsSquare k ∨ IsSquare (k + 1) := by
  sorry

end OMA.S_oeis_a161460
