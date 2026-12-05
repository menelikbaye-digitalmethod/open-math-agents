import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Divisors

/-!
# OEIS A384149: 2-densely-aggregated composition of sigma(n) and the symmetric representation of sigma(n)

Source: https://oeis.org/A384149

Row `n` of OEIS A384149 is obtained by listing the divisors of `n` in increasing
order, grouping adjacent divisors into the same 2-dense aggregate whenever they
differ by a factor of at most `2`, and summing each aggregate.

Two conjectures are stated in A384149:
1. Averaging row `n` of A384149 with its reversal yields row `n` of A237270
   (the parts of the symmetric representation of `sigma(n)` defined via
   symmetric Dyck paths), and hence the row lengths equal A237271(n).
2. `T(n, k) = A384226(n, k) * A038712(n) = A384226(n, k) * A000203(n) / A000593(n)`,
   where `A384226(n, k)` is the sum of odd divisors in the `k`-th 2-dense
   aggregate, `A038712(n) = 2^(v_2(n) + 1) - 1`, `A000203(n) = sigma(n)`,
   and `A000593(n)` is the sum of odd divisors of `n`.
-/

namespace OMA.S_oeis_a384149

/-- Sorted list of positive divisors of `n` in increasing order. -/
def sortedDivisors (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => 0 < d ∧ d ∣ n

/-- Helper to split a sorted list into maximal 2-dense contiguous blocks. -/
def splitTwoDenseAux (cur : List ℕ) (last : ℕ) : List ℕ → List (List ℕ)
  | [] => [cur.reverse]
  | x :: xs =>
      if x ≤ 2 * last then splitTwoDenseAux (x :: cur) x xs
      else cur.reverse :: splitTwoDenseAux [x] x xs

/-- Partition a sorted list into maximal contiguous 2-dense sublists
(adjacent elements satisfy `b ≤ 2 * a`). -/
def splitTwoDense : List ℕ → List (List ℕ)
  | [] => []
  | x :: xs => splitTwoDenseAux [x] x xs

/-- The 2-dense sublists of divisors of `n`, in increasing order. -/
def twoDenseBlocks (n : ℕ) : List (List ℕ) :=
  splitTwoDense (sortedDivisors n)

/-- Row `n` of OEIS A384149: sums of the 2-dense blocks of divisors of `n`. -/
def a384149Row (n : ℕ) : List ℕ :=
  (twoDenseBlocks n).map List.sum

/-- Row `n` of OEIS A384226: sums of the odd divisors in each 2-dense block of `n`. -/
def a384226Row (n : ℕ) : List ℕ :=
  (twoDenseBlocks n).map fun b => (b.filter fun d => d % 2 = 1).sum

/-- OEIS A000203: sum of divisors `sigma(n)`. -/
def sigma (n : ℕ) : ℕ :=
  (Nat.divisors n).sum id

/-- OEIS A000593: sum of odd divisors of `n`. -/
def sigmaOdd (n : ℕ) : ℕ :=
  ((Nat.divisors n).filter fun d => d % 2 = 1).sum id

/-- OEIS A038712: `2^(v_2(n) + 1) - 1`. -/
def a038712 (n : ℕ) : ℕ :=
  2 ^ (n.factorization 2 + 1) - 1

/-- Row length `A003056(k) = floor((sqrt(8*k + 1) - 1) / 2)`. -/
def rowLen (k : ℕ) : ℕ :=
  (Nat.sqrt (8 * k + 1) - 1) / 2

/-- OEIS A235791: staircase heights defining the `k`-th symmetric Dyck path. -/
def dyckStaircase (k j : ℕ) : ℕ :=
  if j = 0 ∨ k < j * (j + 1) / 2 then 0 else (k - j * (j - 1) / 2) / j

/-- OEIS A237591: leg lengths in the first half of the `k`-th symmetric Dyck path. -/
def dyckLegHalf (k j : ℕ) : ℕ :=
  dyckStaircase k j - dyckStaircase k (j + 1)

/-- OEIS A237048: step increments between consecutive Dyck paths. -/
def dyckDelta (k j : ℕ) : ℤ :=
  (dyckStaircase k j : ℤ) - (dyckStaircase (k - 1) j : ℤ)

/-- OEIS A249223: widths in the first half of the symmetric representation of `sigma(k)`. -/
def srsWidthHalf (k j : ℕ) : ℤ :=
  (Finset.Icc 1 j).sum fun i => (-1 : ℤ) ^ (i - 1) * dyckDelta k i

/-- OEIS A237593: leg lengths of the full symmetric Dyck path of length `2 * rowLen n`. -/
def dyckLegFull (n j : ℕ) : ℕ :=
  if j ≤ rowLen n then dyckLegHalf n j else dyckLegHalf n (2 * rowLen n + 1 - j)

/-- OEIS A262045: widths along the full symmetric Dyck path of length `2 * rowLen n`. -/
def srsWidthFull (n j : ℕ) : ℤ :=
  if j ≤ rowLen n then srsWidthHalf n j else srsWidthHalf n (2 * rowLen n + 1 - j)

/-- Area of the region of the symmetric representation of `sigma(n)` spanning legs `a..b`. -/
def srsPartArea (n a b : ℕ) : ℤ :=
  ((Finset.Icc a b).sum fun j => (dyckLegFull n j : ℤ) * srsWidthFull n j) -
    if a ≤ rowLen n ∧ rowLen n < b then srsWidthHalf n (rowLen n) else 0

/-- Collect maximal contiguous positive intervals of `f` on `j, j+1, ..., j+rem-1`. -/
def collectPosRuns (f : ℕ → ℤ) (j : ℕ) : ℕ → Option (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, none => []
  | 0, some p => [p]
  | rem + 1, cur =>
      if 0 < f j then
        match cur with
        | none => collectPosRuns f (j + 1) rem (some (j, j))
        | some (a, _) => collectPosRuns f (j + 1) rem (some (a, j))
      else
        match cur with
        | none => collectPosRuns f (j + 1) rem none
        | some p => p :: collectPosRuns f (j + 1) rem none

/-- Row `n` of OEIS A237270: parts of the symmetric representation of `sigma(n)`
defined from the symmetric Dyck paths `D(n)` and `D(n - 1)`. -/
def a237270Row (n : ℕ) : List ℤ :=
  (collectPosRuns (srsWidthFull n) 1 (2 * rowLen n) none).map fun p => srsPartArea n p.1 p.2

/-- OEIS A384149 conjectures:
1. Row `n` of A384149 has the same length as row `n` of A237270 (giving A237271(n)),
   and averaging row `n` of A384149 with its reversal yields row `n` of A237270.
2. For every entry `k`, `T(n, k) = A384226(n, k) * A038712(n) = A384226(n, k) * sigma(n) / sigmaOdd(n)`
   (with exact divisibility `sigmaOdd(n) ∣ sigma(n)`). -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      (a384149Row n).length = (a237270Row n).length ∧
      (∀ k : ℕ, k < (a384149Row n).length →
        2 * (a237270Row n).getD k 0 =
          ((a384149Row n).getD k 0 : ℤ) + ((a384149Row n).reverse.getD k 0 : ℤ)) ∧
      (∀ k : ℕ, k < (a384149Row n).length →
        (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * a038712 n ∧
        (a384149Row n).getD k 0 = (a384226Row n).getD k 0 * (sigma n / sigmaOdd n) ∧
        sigmaOdd n ∣ sigma n) := by
  sorry

end OMA.S_oeis_a384149
