import Mathlib

/-!
# OEIS A346211: consecutive values of the Kempner function never coincide

Source: https://oeis.org/A346211
Credit: Sudharsan Rajendiran

A346211 lists the numbers `m` such that `|K(m+1) - K(m)| = 1`, where `K(m) = A002034(m)` is the
Kempner function: the smallest positive `k` such that `m` divides `k!`. The entry records the
conjecture of Florentin Smarandache (Muller, 1990) and Tutescu (1996) that there is no number `m`
such that `K(m) = K(m+1)` (verified by Weisstein (2004) up to `m = 10^9`). We state this
conjecture.

Conventions: `K m = sInf {k | 0 < k ∧ m ∣ k!}` (so `K 1 = 1`, as in A002034; the set is nonempty
for `m ≥ 1` since `m ∣ m!`). The conjecture is `∀ m ≥ 1, K m ≠ K (m+1)`.
-/

namespace OMA.S_oeis_a346211

/-- The Kempner function A002034: the least positive `k` with `m ∣ k!`. -/
noncomputable def K (m : ℕ) : ℕ := sInf {k | 0 < k ∧ m ∣ k.factorial}

theorem main : ∀ m : ℕ, 1 ≤ m → K m ≠ K (m + 1) := by
  sorry

end OMA.S_oeis_a346211
