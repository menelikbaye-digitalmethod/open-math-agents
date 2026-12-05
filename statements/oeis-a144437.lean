import Mathlib

/-!
# A144437: Period 3: repeat [3, 3, 1].

Source: https://oeis.org/A144437

Formalizes the periodicity in the entry: a(n+3) = a(n).
The OEIS conjecture "a(n) is the separatix, see A045944" is not formalized here.

Conventions: offset 1.
-/

namespace OMA.S_oeis_a144437

/-- `a(n) = 1` if `3 ∣ n`, else `3`, for `n ≥ 1`. -/
def a (n : ℕ) : ℕ := if n % 3 = 0 then 1 else 3

/-- `a(n + 3) = a(n)` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a (n + 3) = a n := by
  sorry

end OMA.S_oeis_a144437
