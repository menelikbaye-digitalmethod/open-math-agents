import Mathlib

/-!
# OEIS A202056: Smallest d such that Mordell's elliptic curve x^3-y^2=d (for positive d) has an integral point in the quadratic extension sqrt(A202057(n)).

Source: https://oeis.org/A202056
OEIS: The existence of such d for each A202057(n) is conjectural following the conjecture in A201278.
Only the listed initial terms are encoded (offset 1).
-/

namespace OMA.S_oeis_a202056

def a202056 (n : ℕ) : ℕ :=
  [648, 219375, 41472, 6021000, 1482975, 69641775, 3888000, 483568488].getD (n - 1) 0

theorem main : ∀ n : ℕ, 1 ≤ n → n ≤ 8 → 648 ≤ a202056 n := by
  sorry

end OMA.S_oeis_a202056
