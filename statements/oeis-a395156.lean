import Mathlib

/-!
# OEIS A395156

Square array read by antidiagonals upwards: `T(n, k)` is the `n`-th positive integer `j`
such that the symmetric representation of `sigma(j)` (OEIS A237270 / A249351) has `2 * k`
parts and two parts meet at the center of the Dyck paths (`n >= 1, k >= 1`).

OEIS conjecture:
> Conjecture: T(n,k) is the n-th number j with exactly 2*k 2-dense sublists of divisors
> and 2*A033676(j) = A033677(j) - 1.
-/

namespace OMA.S_oeis_a395156

/-- OEIS A003056(`j`): largest `c` with `c * (c + 1) <= 2 * j`. -/
def srsRowLen (j : ℕ) : ℕ :=
  (Nat.sqrt (8 * j + 1) - 1) / 2

/-- OEIS A235791(`j`, `k`) = `ceil((j + 1) / k - (k + 1) / 2)` for `1 <= k <= srsRowLen j`,
and `0` otherwise. -/
def srsLegTail (j k : ℕ) : ℕ :=
  if 1 ≤ k ∧ k * (k + 1) ≤ 2 * j then
    (2 * (j + 1) - k * (k + 1) + 2 * k - 1) / (2 * k)
  else
    0

/-- OEIS A237048(`j`, `i`): `1` if `i` is odd and `i | j`, or `i` is even and `i | (j - i / 2)`;
otherwise `0`. -/
def a237048 (j i : ℕ) : ℤ :=
  if i % 2 = 1 then
    if i ∣ j then 1 else 0
  else
    if i ∣ (j - i / 2) then 1 else 0

/-- OEIS A249223(`j`, `k`): width of the `k`-th leg of `SRS(j)`. -/
def srsLegWidth (j k : ℕ) : ℤ :=
  ∑ i ∈ Finset.Icc 1 k, (if i % 2 = 1 then a237048 j i else -a237048 j i)

/-- The left half (length `j`) of the full width list of `SRS(j)` (OEIS A249351),
repeating each leg width `srsLegWidth j k` by its leg length `srsLegTail j k - srsLegTail j (k + 1)`. -/
def srsWidthsHalf (j : ℕ) : List ℤ :=
  ((List.range (srsRowLen j)).map fun idx =>
    let k := idx + 1
    List.replicate (srsLegTail j k - srsLegTail j (k + 1)) (srsLegWidth j k)).flatten

/-- The full palindromic width list (length `2 * j - 1`) of `SRS(j)` (OEIS A249351). -/
def srsWidthsFull (j : ℕ) : List ℤ :=
  let h := srsWidthsHalf j
  h ++ h.reverse.tail

/-- Count the number of maximal contiguous runs of strictly positive entries in a list. -/
def countPosRunsAux (inRun : Bool) : List ℤ → ℕ
  | [] => 0
  | x :: xs =>
      if 0 < x then
        (if inRun then 0 else 1) + countPosRunsAux true xs
      else
        countPosRunsAux false xs

/-- Number of parts in the symmetric representation of `sigma(j)` (OEIS A237271). -/
def srsNumParts (j : ℕ) : ℕ :=
  countPosRunsAux false (srsWidthsFull j)

/-- Two parts of `SRS(j)` meet at the center of the Dyck paths iff the center width
(at index `j - 1`) is `0` and its immediate neighbor (at index `j - 2`) is positive. -/
def srsPartsMeetCenter (j : ℕ) : Prop :=
  2 ≤ j ∧ (srsWidthsFull j)[j - 1]? = some 0 ∧
    ∃ w : ℤ, (srsWidthsFull j)[j - 2]? = some w ∧ 0 < w

/-- Sorted list of positive divisors of `j`. -/
def sortedDivisors (j : ℕ) : List ℕ :=
  (List.range (j + 1)).filter fun d => 1 ≤ d ∧ d ∣ j

/-- Number of maximal 2-dense sublists of the sorted divisors of `j` (OEIS A174973):
`1` plus the number of consecutive divisor pairs `(d_i, d_{i+1})` with `d_{i+1} > 2 * d_i`. -/
def countDenseGaps : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => (if 2 * a < b then 1 else 0) + countDenseGaps (b :: rest)

def numTwoDenseSublists (j : ℕ) : ℕ :=
  if j = 0 then 0 else 1 + countDenseGaps (sortedDivisors j)

/-- OEIS A033676(`j`): largest divisor of `j` not exceeding `sqrt(j)`. -/
def a033676 (j : ℕ) : ℕ :=
  ((sortedDivisors j).filter fun d => d * d ≤ j).getLastD 0

/-- OEIS A033677(`j`): smallest divisor of `j` at least `sqrt(j)` (`j / a033676 j`). -/
def a033677 (j : ℕ) : ℕ :=
  j / a033676 j

/-- OEIS A395156 conjecture: for every `k >= 1`, the set of positive integers `j` whose
symmetric representation of `sigma(j)` has `2 * k` parts with two parts meeting at the center
equals the set of positive integers `j` with `2 * k` 2-dense sublists of divisors and
`2 * A033676(j) = A033677(j) - 1` (and hence their `n`-th elements coincide for all `n >= 1`). -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∀ j : ℕ, 1 ≤ j →
      ((srsNumParts j = 2 * k ∧ srsPartsMeetCenter j) ↔
       (numTwoDenseSublists j = 2 * k ∧ 2 * a033676 j = a033677 j - 1)) := by
  sorry

end OMA.S_oeis_a395156
