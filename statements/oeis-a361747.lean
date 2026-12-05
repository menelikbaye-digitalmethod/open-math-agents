import Mathlib

/-!
# OEIS A361747: lexicographically earliest sequence with adjacent terms sharing a balanced trit

Source: https://oeis.org/A361747
Credit: Sudharsan Rajendiran

A361747 (offset 1) is the lexicographically earliest sequence of distinct positive integers such that
`a(n)` and `a(n-1)` share at least one identical trit at the same position in their balanced ternary
representations. It starts `1, 4, 2, 3, 6, 5, 7, 8, 9, 10, 11, 12, 13, 16, 14, ...`.
The entry conjectures: suppose `n` is the `x`-th fixed point such that `n-1` is not a fixed point.
Then for all `k` such that `n < k < (3^(x+2)+1)/2`, `k` is also a fixed point.

Conventions: balanced ternary digits are listed least significant first, with values in `{-1, 0, 1}`;
positions are aligned at the least significant trit and only positions present in both
representations are compared (comparing with leading zeros gives the same sequence for the first
4000 terms, as we checked). Since a fresh large number with the same last trit as the previous term
is always admissible, the lexicographically earliest sequence is the greedy one, built here by
always choosing the least admissible unused positive integer. A fixed point is an index `n >= 1` with
`a(n) = n`. A run start is a fixed point `n >= 2` with `n - 1` not a fixed point; the trivial fixed
point `n = 1` (for which `n - 1 = 0` is not an index) is not counted, which is what makes the
counting agree with the data: the run starts are `7, 17, 44, 125, 368, ...` for `x = 1, 2, 3, ...`.
`n` is the `x`-th run start when exactly `x` run starts are `<= n`. Since `3^(x+2)+1` is even,
`k < (3^(x+2)+1)/2` is written as `2 * k < 3^(x+2) + 1`.
-/

namespace OMA.S_oeis_a361747

/-- Balanced ternary digits of `n`, least significant first, with values in `{-1, 0, 1}`. -/
def bt : ℕ → List ℤ
  | 0 => []
  | n + 1 =>
    if (n + 1) % 3 = 2 then -1 :: bt ((n + 2) / 3) else ((n + 1) % 3 : ℕ) :: bt ((n + 1) / 3)
termination_by n => n
decreasing_by all_goals omega

/-- `x` and `y` have an identical trit at some position present in both balanced ternary
representations (positions aligned at the least significant trit). -/
def Share (x y : ℕ) : Prop := ∃ p ∈ List.zip (bt x) (bt y), p.1 = p.2

/-- The greedy step: the least positive integer not in `l` sharing a trit with the newest term. -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {c : ℕ | 0 < c ∧ c ∉ l ∧ Share (l.headD 0) c}

/-- `terms k` is the list of the first `k + 1` terms, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A361747(n) for `n >= 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- `n` is a fixed point (`n >= 1`, `a(n) = n`). -/
def IsFixed (n : ℕ) : Prop := 1 ≤ n ∧ a n = n

/-- `n >= 2` is a fixed point while `n - 1` is not. -/
def IsStart (n : ℕ) : Prop := 2 ≤ n ∧ IsFixed n ∧ ¬ IsFixed (n - 1)

open Classical in
/-- The number of run starts `<= n`. -/
noncomputable def startCount (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter IsStart).card

theorem main :
    ∀ n k : ℕ, IsStart n → n < k → 2 * k < 3 ^ (startCount n + 2) + 1 → IsFixed k := by
  sorry

end OMA.S_oeis_a361747
