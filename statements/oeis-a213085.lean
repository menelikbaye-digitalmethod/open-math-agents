import Mathlib

/-!
# OEIS A213085: First occurrence of n in A212844

Source: https://oeis.org/A213085
Credit: Sudharsan Rajendiran

A212844(n) = `2^(n+2) mod n` (offset 1; 0, 0, 2, 0, 3, 4, 1, 0, ...), and A213085(n) is the first
occurrence of `n` in A212844. It is conjectured that every integer `n ≥ 0` appears in A212844 at
least once, and therefore every `a(n)` is defined. We state this conjecture: for every `k : ℕ` there
is `n ≥ 1` with `2^(n+2) mod n = k`.
-/

namespace OMA.S_oeis_a213085

/-- A212844(n) = 2^(n+2) mod n. -/
def b (n : ℕ) : ℕ := 2 ^ (n + 2) % n

theorem main : ∀ k : ℕ, ∃ n : ℕ, 1 ≤ n ∧ b n = k := by
  sorry

end OMA.S_oeis_a213085
