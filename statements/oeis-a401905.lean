import Mathlib

/-!
# OEIS A401905: least m such that k/2^n is fusible for every k ≥ m

Source: https://oeis.org/A401905
Credit: Sudharsan Rajendiran

Fusible numbers form the smallest set `F` containing `0` such that `(x + y + 1)/2 ∈ F` whenever
`x, y ∈ F` and `|x - y| < 1`. The entry states that the least fusible number greater than `5/2` is
`5/2 + 2^(-51)` (derived there from `a(52) = 5*2^51 + 2`), which is the value predicted by the Main
Conjecture in Xu's survey on fusible numbers (Table 1). We state this claim.

Conventions: fusible numbers are rational, so we work in `ℚ`; the smallest closed set is encoded
as membership in every set containing `0` and closed under the fuse operation.
-/

namespace OMA.S_oeis_a401905

/-- `x` is fusible: it lies in every set of rationals that contains `0` and contains
`(a + b + 1)/2` whenever it contains `a` and `b` with `|a - b| < 1`. -/
def Fusible (x : ℚ) : Prop :=
  ∀ S : Set ℚ, 0 ∈ S → (∀ a ∈ S, ∀ b ∈ S, |a - b| < 1 → (a + b + 1) / 2 ∈ S) → x ∈ S

/-- The least fusible number greater than `5/2` is `5/2 + 2^(-51)`. -/
theorem main : IsLeast {x : ℚ | Fusible x ∧ 5 / 2 < x} (5 / 2 + 1 / 2 ^ 51) := by
  sorry

end OMA.S_oeis_a401905
