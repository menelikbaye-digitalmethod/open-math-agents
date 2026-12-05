import Mathlib

/-!
# A147672: a(n) = a(n-2) + 2^(n-1) + 5 for n>3, a(0..3) = (0,1,2,7).

Source: https://oeis.org/A147672
Credit: OEIS A147672

Formalizes the recurrence for n > 3 with initial values a(0..3) = 0, 1, 2, 7.
Conventions: offset 0; natural subtraction; powers in ℕ.
-/

namespace OMA.S_oeis_a147672

/-- a(0)=0, a(1)=1, a(2)=2, a(3)=7, a(n) = a(n-2) + 2^(n-1) + 5 for n ≥ 4. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 7
  | n + 4 => a (n + 2) + 2 ^ (n + 3) + 5

/-- Initial values and the recurrence for n > 3. -/
theorem main : a 0 = 0 ∧ a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 7 ∧
    ∀ n : ℕ, 3 < n → a n = a (n - 2) + 2 ^ (n - 1) + 5 := by
  sorry

end OMA.S_oeis_a147672
