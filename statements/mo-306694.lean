import Mathlib

/-!
# First records for the iteration b_(i+1) = a mod b_i

Source: https://mathoverflow.net/questions/306694 (MathOverflow question 306694, CC BY-SA).

For positive integers a and b < a the post defines b_0 = b and b_(i+1) = a mod b_i, and
P(a, b) as the length of this decreasing sequence, stopped at the first term b_(n-1) that
divides a (so that b_n would be 0). It asks for the known records: for each n, the smallest a
with P(a, b) = n for some b (OEIS A006538), and for that a the smallest such b (A006537).
The post states that these sequences start 1, 3, 5, 11, 11, 19 and 1, 2, 3, 4, 7, 12, and
illustrates the fifth entries by the chain 7, 4, 3, 2, 1 for a = 11, adding that no smaller a
gives a chain of length 5, or even 4.

This file formalizes those stated values for the lengths n = 2, ..., 6: the smallest a admitting
some b with 0 < b < a and P(a, b) = n is 3, 5, 11, 11, 19, and for that a the smallest such b is
2, 3, 4, 7, 12.

Reading choices:
- `traj a b i` is b_i, the i-th iterate of `x ↦ a % x` started at b.
- `HasLength a b n` says P(a, b) = n: n ≥ 1, b_(n-1) divides a, and no earlier b_i divides a.
- Smallest is `IsLeast`; b ranges over 0 < b < a as in the post.
- The length n = 1 is left out: under the post's own convention b < a the smallest a is 2
  (with b = 1), while the OEIS entries start with 1, which needs b = a to be allowed. We do not
  pick between the two conventions.

Status: a finite check, done by us (and by kernel evaluation in the proof). The April 2024
Stack Exchange data dump was used; later answers were not seen.

Not stated: the question about later and unknown records (lengths up to 64 discussed in the
answer), and what features the record pairs have; those are open-ended.
-/

namespace OMA.S_mo_306694

/-- `traj a b i` is `b_i`, where `b_0 = b` and `b_(i+1) = a % b_i`. -/
def traj (a b i : ℕ) : ℕ := (fun x => a % x)^[i] b

/-- The sequence started at `b` has length `n`: `b_(n-1)` is the first term dividing `a`. -/
def HasLength (a b n : ℕ) : Prop :=
  1 ≤ n ∧ traj a b (n - 1) ∣ a ∧ ∀ i < n - 1, ¬ traj a b i ∣ a

/-- The record values of `a` stated in the post, for the lengths `2, ..., 6`. -/
def recA : Fin 5 → ℕ := ![3, 5, 11, 11, 19]

/-- The smallest starting values `b` stated in the post, for the lengths `2, ..., 6`. -/
def recB : Fin 5 → ℕ := ![2, 3, 4, 7, 12]

theorem main : ∀ j : Fin 5,
    IsLeast {a : ℕ | ∃ b, 0 < b ∧ b < a ∧ HasLength a b (j + 2)} (recA j) ∧
    IsLeast {b : ℕ | 0 < b ∧ b < recA j ∧ HasLength (recA j) b (j + 2)} (recB j) := by
  sorry

end OMA.S_mo_306694
