import Mathlib

/-!
# Nonnegativity of the descending-dungeon difference A131011

The decimal digits of each integer from 10 through n are interpreted in a new
base. The base is computed from the innermost subscript outwards. A121263
puts 10 on the outside and n on the inside. A121295 uses the reverse order.
The OEIS index is n = 10 + k. Evaluating the innermost integer in base 10
gives that integer itself.

Sources: https://oeis.org/A131011, https://oeis.org/A121263, https://oeis.org/A121295.
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a131011

/-- Evaluate the decimal digits of m in base b. -/
def readBase (m b : ℕ) : ℕ := Nat.ofDigits b (Nat.digits 10 m)

/-- Apply the maps for 10 through 9 + r, with the smallest integer outermost. -/
def ascending : ℕ → ℕ → ℕ
  | 0, b => b
  | r+1, b => ascending r (readBase (10+r) b)

/-- Apply the same maps with the largest integer outermost. -/
def descending : ℕ → ℕ → ℕ
  | 0, b => b
  | r+1, b => readBase (10+r) (descending r b)

/-- The difference A121295(n) − A121263(n) is nonnegative at every OEIS index. -/
theorem main : ∀ k : ℕ, ascending (k+1) 10 ≤ descending (k+1) 10 := by
  sorry

end OMA.S_oeis_a131011
