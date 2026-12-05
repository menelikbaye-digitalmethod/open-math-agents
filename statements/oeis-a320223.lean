import Mathlib

/-!
# A320223 / A075019: every prime occurs in A075019

Source: https://oeis.org/A320223

Credit: @max-otc

Conjecture: every prime appears as a term of A075019, where A075019(1) = 1 and, for n > 1,
A075019(n) is the smallest prime divisor of the concatenation 123...n written in base 10.
Offset 1. Stated as: for every prime p there is n ≥ 1 with a n = p.
-/

namespace OMA.S_oeis_a320223

/-- Concatenation of the decimal numbers 1, 2, ..., k (with concat 0 = 0). -/
def concat : ℕ → ℕ
  | 0 => 0
  | k + 1 => concat k * 10 ^ (Nat.digits 10 (k + 1)).length + (k + 1)

/-- A075019: a 1 = 1, and for n > 1 the smallest prime factor of the concatenation 123...n. -/
def a (n : ℕ) : ℕ := if n = 1 then 1 else Nat.minFac (concat n)

theorem main : ∀ p : ℕ, p.Prime → ∃ n : ℕ, 1 ≤ n ∧ a n = p := by
  sorry

end OMA.S_oeis_a320223
