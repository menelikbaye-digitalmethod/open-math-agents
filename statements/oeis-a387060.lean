import Mathlib

/-!
# OEIS A387060: the only k with both 16*3^k+1 and 16*3^k-1 prime is k = 3

Source: https://oeis.org/A387060
Credit: @max-otc

Conjecture: the only intersection of A387060 (k with 16*3^k+1 prime) and A385115 (k with 16*3^k-1 prime) is k = 3.
Conventions: k ranges over all naturals (A387060 lists k = 0 as a term; k = 0 gives 16 - 1 = 15, not prime, so it is not in the intersection). The subtraction 16*3^k - 1 is in ℕ and never truncates.
Not stated here: the heuristic covering-system comments and the Dan-number remark (A027856).
-/

namespace OMA.S_oeis_a387060

/-- A387060: k such that 16 * 3^k + 1 is prime. -/
abbrev A387060 (k : ℕ) : Prop := Nat.Prime (16 * 3 ^ k + 1)

/-- A385115: k such that 16 * 3^k - 1 is prime. -/
abbrev A385115 (k : ℕ) : Prop := Nat.Prime (16 * 3 ^ k - 1)

theorem main : {k : ℕ | A387060 k} ∩ {k : ℕ | A385115 k} = {3} := by
  sorry

end OMA.S_oeis_a387060
