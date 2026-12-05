import Mathlib

/-!
# A218616: The infinite trunk of beanstalk (A179016) with reversed subsections.

Source: https://oeis.org/A218616
Credit: @sobrien032

"This contains the terms in the infinite trunk of beanstalk (A179016) listed in partially
reversed manner: after the initial zero each subsequence lists A213709(n) successive terms
from A179016, descending from (2^n)-1 downwards, usually down to 2^(n-1) (conjectured to
indeed be a power of 2 in each case, apart from 2 itself missing from the beginning of the
sequence)."

A218616 has offset 0,3. We use its irregular-table description, with row 0 equal to [0]
and entries within each row numbered from 0. Reading rows in order gives the
flattened sequence. The positive row with top 2^(m+1)-1 descends
by subtracting the number of binary 1-bits at each step. It stops just before 2^m-1,
which has already been listed. The entry's examples specify A213709(n-1) entries for
row n. The quoted comment's n in A213709(n) is the zero-based block index m = n-1.
A213709 starts at index 0. Its value at m is the number of steps from 2^(m+1)-1 to
2^m-1, given by the difference of the two A071542 counts of steps to reach zero.

A179016 has offset 0,3 and follows the unique strictly increasing infinite path
up from 0 in the predecessor map. We use its OEIS description by descent from
Mersenne numbers: the term at index i is obtained by going down from 2^i-1 until
the number of remaining steps to 0 is i. The consecutive trunk block for row m+1
has indices from one past the depth of 2^m-1 through the depth of 2^(m+1)-1.
The positive rows list these blocks in descending order. Their last terms are 2^m,
except that row 2 is [3], and 2 is absent from the trunk and hence from the table.
-/

namespace OMA.S_oeis_a218616

/-- A000120: the number of ones among the binary digits. -/
def ones (x : ℕ) : ℕ := (Nat.digits 2 x).sum

/-- A011371: the predecessor in the binary beanstalk. -/
def step (x : ℕ) : ℕ := x - ones x

/-- A071542: the number of predecessor steps to zero. -/
def depth (x : ℕ) : ℕ :=
  if x = 0 then 0 else depth (step x) + 1
termination_by x
decreasing_by
  rename_i hx
  have zeroValue (l : List ℕ) (h : l.sum = 0) : Nat.ofDigits 2 l = 0 := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      simp only [List.sum_cons] at h
      rw [Nat.ofDigits_cons, show a = 0 by omega, ih (by omega)]
  have hs : 0 < ones x := by
    unfold ones
    by_contra! h
    exact hx ((Nat.ofDigits_digits 2 x).symm.trans
      (zeroValue _ (Nat.eq_zero_of_le_zero h)))
  unfold step
  omega

/-- The Mersenne number at the top of row n, including 0 at n = 0. -/
def top (n : ℕ) : ℕ := 2 ^ n - 1

/-- A213709, indexed from 0. -/
def a213709 (m : ℕ) : ℕ := depth (top (m + 1)) - depth (top m)

/-- A179016, indexed from 0, by descent from a Mersenne number of sufficient depth. -/
def a179016 (i : ℕ) : ℕ := (step^[depth (top i) - i]) (top i)

/-- A218616 as its irregular table, with each row in its listed order. -/
def row : ℕ → List ℕ
  | 0 => [0]
  | m + 1 => List.ofFn (fun j : Fin (a213709 m) => (step^[j.val]) (top (m + 1)))

theorem main :
    row 0 = [0] ∧
    (∀ m : ℕ,
      row (m + 1) =
        List.ofFn (fun j : Fin (a213709 m) => a179016 (depth (top (m + 1)) - j.val)) ∧
      (row (m + 1)).getLast? = some (if m = 1 then 3 else 2 ^ m)) ∧
    (∀ i : ℕ, (∃ n : ℕ, a179016 i ∈ row n) ∧ a179016 i ≠ 2) := by
  sorry

end OMA.S_oeis_a218616
