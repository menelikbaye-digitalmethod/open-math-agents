import Mathlib

/-!
# A375265: a(n) = n/3 if n mod 3 = 0; otherwise a(n) = n/2 if n mod 2 = 0; otherwise a(n) = 3*n + 1.

Source: https://oeis.org/A375265
Credit: @max-otc
-/

namespace OMA.S_oeis_a375265

/-- A375265 as specified by its defining cases. -/
def a (n : ℕ) : ℕ :=
  if n % 3 = 0 then n / 3 else if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main : ∀ n : ℕ,
    a n = if n % 3 = 0 then n / 3 else if n % 2 = 0 then n / 2 else 3 * n + 1 := by
  sorry

end OMA.S_oeis_a375265
