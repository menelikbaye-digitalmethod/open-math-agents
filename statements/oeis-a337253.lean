import Mathlib

/-!
# OEIS A337253: every natural number occurs as an absolute value

Source: https://oeis.org/A337253

Credit: @max-otc

Claim: with a(0)=0, a(1)=1, a(2n)=b(a(n)^2), a(2n+1)=b(a(n)+a(n-1)) for n ≥ 1,
and b(k)=|k|·(-1)^k, the set of values {|a(n)|} contains every natural number.
Conventions: offset 0; the recurrences are used for indices n ≥ 2, and a(0), a(1) are the initial values.
Natural numbers include 0 (a(0)=0).
-/

namespace OMA.S_oeis_a337253

/-- b(k) = |k| * (-1)^k. -/
def b (k : ℤ) : ℤ := |k| * (-1) ^ k.natAbs

/-- The sequence A337253, offset 0. -/
def a : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) =>
    if (n + 2) % 2 = 0 then b (a ((n + 2) / 2) ^ 2)
    else b (a ((n + 2) / 2) + a ((n + 2) / 2 - 1))
decreasing_by all_goals omega

theorem main : ∀ k : ℕ, ∃ n : ℕ, (a n).natAbs = k := by
  sorry

end OMA.S_oeis_a337253
