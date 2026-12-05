import Mathlib

/-!
# OEIS A182580: position of first occurrence of n in A182576

Source: https://oeis.org/A182580
Credit: @max-otc

Claim: for all k > 12, a(2k) = a(2k-1) + 1, where a(n) is the least m with A182576(m) = n.
Conventions: offset 0 for both sequences. A182576(m) is the number of 1's in the Zeckendorf
representation of m^2, computed as the length of Mathlib's `Nat.zeckendorf (m^2)`.
a(n) is defined with `sInf` of the set of positions m (starting at 0) where A182576 m = n.
-/

namespace OMA.S_oeis_a182580

/-- A182576(m): number of 1's in the Zeckendorf representation of m^2. -/
def A182576 (m : ℕ) : ℕ := (Nat.zeckendorf (m ^ 2)).length

/-- A182580(n): position of first occurrence of n in A182576 (offset 0). -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | A182576 m = n}

theorem main : ∀ k : ℕ, 12 < k → a (2 * k) = a (2 * k - 1) + 1 := by
  sorry

end OMA.S_oeis_a182580
