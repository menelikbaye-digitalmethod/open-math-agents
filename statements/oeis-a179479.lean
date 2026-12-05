import Mathlib

/-!
# OEIS A179479: a(n) > 0 for all n

Source: https://oeis.org/A179479
Credit: @max-otc

Claim: a(n) is the smallest prime q > a(n-1) such that, for the previous prime p and the next prime r, the fraction (q-p)/(r-q) has denominator 2 (n odd) or 1 (n even), and a(n) = 0 if no such prime exists. The conjecture is that a(n) > 0 for all n ≥ 1.
Conventions: offset 1, a(0) = 0 as a base value, so the first term only needs q > 0. The denominator is that of the reduced rational number (Rat.den). The prime q must be at least 3 so that a previous prime exists. The value 0 for a missing term comes from sInf of the empty set.
-/

namespace OMA.S_oeis_a179479

/-- Previous prime before a prime q (meaningful for q ≥ 3). -/
noncomputable def prevP (q : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime q - 1)

/-- Next prime after a prime q. -/
noncomputable def nextP (q : ℕ) : ℕ := Nat.nth Nat.Prime (Nat.count Nat.Prime q + 1)

/-- Condition on q for index m: q is a prime ≥ 3 and the reduced denominator of (q-p)/(r-q) is 2 for odd m and 1 for even m. -/
noncomputable def ok (m q : ℕ) : Prop :=
  q.Prime ∧ 3 ≤ q ∧
    ((((q : ℚ) - (prevP q : ℚ)) / ((nextP q : ℚ) - (q : ℚ))).den = if m % 2 = 1 then 2 else 1)

/-- The sequence, with a 0 = 0 as the starting value and a(n) = 0 when no suitable prime exists. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => sInf {q : ℕ | a n < q ∧ ok (n + 1) q}

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a179479
