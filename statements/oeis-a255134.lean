import Mathlib

/-!
# OEIS A255134: first differences of A097764

Source: https://oeis.org/A255134
Credit: @max-otc

Claim: a(n) = A097764(n+1) - A097764(n) satisfies a(n) > 1 for all n ≥ 1.
Conventions: A097764 is the increasing enumeration of the distinct numbers (k*p)^p, p prime, k ≥ 1, with offset 1. A255134 also has offset 1.
Not stated here: the empirical observation that the minimum over n ≤ 10^7 is 9.
-/

namespace OMA.S_oeis_a255134

/-- Membership predicate for A097764: m = (k*p)^p with p prime and k ≥ 1. -/
def inS (m : ℕ) : Prop := ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ m = (k * p) ^ p

/-- A097764 with offset 1: the increasing enumeration of the set of such numbers. -/
noncomputable def A097764 (n : ℕ) : ℕ := Nat.nth inS (n - 1)

/-- A255134: first differences of A097764, offset 1. -/
noncomputable def a (n : ℕ) : ℤ := (A097764 (n + 1) : ℤ) - (A097764 n : ℤ)

theorem main : ∀ n : ℕ, 1 ≤ n → 1 < a n := by
  sorry

end OMA.S_oeis_a255134
