import Mathlib

/-!
# OEIS A362334: a(n) = phi(n) + phi(n+2)

Source: https://oeis.org/A362334
Credit: @max-otc

Claim: for all n ≥ 1, a(2n) ≤ a(2n-1) and a(2n) < a(2n+1), where a(n) = phi(n) + phi(n+2).
Conventions: offset 1, so n ranges over n ≥ 1 and 2n-1 ≥ 1 (no truncated subtraction issue).
-/

namespace OMA.S_oeis_a362334

/-- `a n = φ(n) + φ(n+2)`, as in A362334 (offset 1). -/
def a (n : ℕ) : ℕ := Nat.totient n + Nat.totient (n + 2)

theorem main : ∀ n : ℕ, 1 ≤ n → a (2 * n) ≤ a (2 * n - 1) ∧ a (2 * n) < a (2 * n + 1) := by
  sorry

end OMA.S_oeis_a362334
