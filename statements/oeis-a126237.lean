import Mathlib

/-!
# A126237: Length of row n in table A126014.

Source: https://oeis.org/A126237

Formalizes the OEIS conjecture: a(n) = floor(log_2 n) unless n = 3*2^k - 1,
in which case a(n) = floor(log_2 n) - 1. Offset 3.

Conventions: offset 3; `Nat.log 2` is floor(log_2).
-/

namespace OMA.S_oeis_a126237

/-- Conjectured closed form of a(n), offset 3. -/
def a (n : ℕ) : ℕ :=
  if (∃ k < n, n = 3 * 2 ^ k - 1) then Nat.log 2 n - 1 else Nat.log 2 n

/-- a(n) = floor(log_2 n) unless n = 3*2^k - 1. -/
theorem main : ∀ n, 3 ≤ n →
    a n = if (∃ k < n, n = 3 * 2 ^ k - 1) then Nat.log 2 n - 1 else Nat.log 2 n := by
  sorry

end OMA.S_oeis_a126237
