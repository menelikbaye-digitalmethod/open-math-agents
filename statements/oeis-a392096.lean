import Mathlib

/-!
# OEIS A392096

Numbers `k` for which the width pattern of the symmetric representation of `sigma(k)`,
`SRS(k)` (OEIS A341969 / A249223 / A237048), has the form
`1, 2, 1, 0, 1, 2, 1, 0, ..., 0, 1, 2, 1` containing at least one `0`.

OEIS conjecture:
> Conjecture: All numbers k in this sequence are abundant with 2k < sigma(k) < 8k/3;
> true for k <= 10^9.
-/

namespace OMA.S_oeis_a392096

/-- Row `k` of OEIS A341970: the sorted list of indices `j >= 1` with `j * (j + 1) <= 2 * k`
where OEIS A237048(`k`, `j`) = 1 (i.e., `j | k` when `j` is odd, and `j | (k - j / 2)` when `j` is even). -/
def srsPositions (k : ℕ) : List ℕ :=
  (List.range (2 * k + 1)).filter fun j =>
    1 ≤ j ∧ j * (j + 1) ≤ 2 * k ∧
      if j % 2 = 1 then j ∣ k else j ∣ (k - j / 2)

/-- The left half of the width pattern of `SRS(k)` (OEIS A341971 `widthL`):
cumulative sums of `+1` (for odd `j`) and `-1` (for even `j`) along `srsPositions k`. -/
def srsWidthHalf (k : ℕ) : List ℤ :=
  ((srsPositions k).scanl (fun acc j => if j % 2 = 1 then acc + 1 else acc - 1) 0).tail

/-- The full palindromic width pattern of `SRS(k)` (OEIS A341969). -/
def srsWidthPattern (k : ℕ) : List ℤ :=
  let wL := srsWidthHalf k
  wL ++ wL.reverse.tail

/-- The alternating `1 2 1 0 1 2 1 ... 0 1 2 1` width pattern containing at least one `0`,
i.e., `r >= 2` blocks of `[1, 2, 1]` separated by `0`. -/
def IsTargetWidthPattern (wp : List ℤ) : Prop :=
  ∃ r : ℕ, 2 ≤ r ∧ wp = (List.replicate (r - 1) [1, 2, 1, 0]).flatten ++ [1, 2, 1]

/-- OEIS A392096 conjecture: every `k >= 1` whose `SRS(k)` width pattern has the form
`1 2 1 0 1 2 1 ... 0 1 2 1` (with at least one `0`) satisfies `2k < sigma(k) < 8k/3`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → IsTargetWidthPattern (srsWidthPattern k) →
      2 * k < ∑ d ∈ k.divisors, d ∧ 3 * (∑ d ∈ k.divisors, d) < 8 * k := by
  sorry

end OMA.S_oeis_a392096
