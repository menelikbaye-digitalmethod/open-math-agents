import Mathlib

/-!
# A080799: Number of divide by 2 and add 1 operations required to reach ...,7,8,4,2,1 when started at n.

Source: https://oeis.org/A080799
Credit: @sobrien032

The board quotes Cino Hilliard’s comment:
“A 3x+1 - type sequence cannot contain ..., 7, 8, 4, 2, 1 because 7 is odd and the
recurrence will always yield 22 as the number that follows 7. So the x+1 conjecture
has a property the 3x+1 conjecture does not have. The link will allow you to try
very large numbers for these conjectures.”

Both recurrences start at a positive integer and divide even values exactly by 2.
At an odd value `x` the next value is `p * x + 1`, with `p = 1` for x+1 and `p = 3`
for 3x+1, as in the entry’s PARI program. The specified property is occurrence of
the five displayed values as a consecutive block. The ellipsis allows an earlier
prefix of any length, including zero. Time zero is the seed, and each step
counts as one iteration. Continuing after reaching 1 gives the cycle `1, 2` for
x+1 or `1, 4, 2` for 3x+1, so the block can only end at the first visit to 1.

The tabulated count has OEIS offset `1,1`. The counts are indexed from 1 and
the first term already exceeds 1. The PARI program enumerates seeds in increasing
order from 1 and prints counts only for runs that encounter 7 after a step and
before reaching 1. Its first printed count is 6, from seed 13. The entry’s formula
is for that count. The quoted comment compares the recurrences, and its final
sentence describes a link for experimenting with them.
-/

namespace OMA.S_oeis_a080799

/-- One step of the recurrence, with `p = 1` or `p = 3`. -/
def step (p x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else p * x + 1

/-- The five consecutive orbit values starting at time `k` are `7, 8, 4, 2, 1`. -/
def hasTargetBlock (p n k : ℕ) : Prop :=
  (step p)^[k] n = 7 ∧
  (step p)^[k + 1] n = 8 ∧
  (step p)^[k + 2] n = 4 ∧
  (step p)^[k + 3] n = 2 ∧
  (step p)^[k + 4] n = 1

/-- The block is impossible under 3x+1, which sends the odd value 7 to 22,
and it occurs under x+1. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∀ k : ℕ, ¬ hasTargetBlock 3 n k) ∧
    Odd (7 : ℕ) ∧ step 3 7 = 22 ∧
    (∃ n : ℕ, 0 < n ∧ ∃ k : ℕ, hasTargetBlock 1 n k) := by
  sorry

end OMA.S_oeis_a080799
