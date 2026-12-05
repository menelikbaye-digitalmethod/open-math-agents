import Mathlib

/-!
# OEIS A399907: Smallest positive integers omitted from the rows of the greedy infinite quasi-barrycade

Source: https://oeis.org/A399907
Credit: Sudharsan Rajendiran

The greedy infinite quasi-barrycade is constructed row by row: suppose the current row has partial
sum `s`; the next term is the smallest positive integer not yet used in that row whose addition does
not create a partial sum occurring anywhere in an earlier (infinite) row. For `n ≥ 2`, A399907(n)
(offset 2) is the smallest positive integer omitted from the `n`-th row, and A399908(n) is the
first element of the `n`-th row. Conjectured in Dębski et al. (as recorded in the entry): every row
except the first omits exactly one positive integer; and `A399907(n) = A399908(n) - 1` for `n ≥ 4`.

Conventions: rows are numbered from 1 and their terms from index 0 (`row n 0` is the first element,
i.e. A399908(n)). `pre F k` lists the first `k` terms of the greedy row built against the set `F` of
forbidden partial sums; `forb n` is the set of all partial sums of rows `1..n`. The greedy choice
always exists (the entry notes the construction is break-free), and is taken as an `sInf`.
The definitions reproduce the listed data of A399907 and A399908 (checked numerically on long
prefixes of the rows).
-/

namespace OMA.S_oeis_a399907

/-- The first `k` terms of the greedy row avoiding the forbidden partial sums `F`. -/
noncomputable def pre (F : Set ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let l := pre F k
    l ++ [sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ l.sum + m ∉ F}]

/-- The greedy row avoiding `F`, as a sequence indexed from 0. -/
noncomputable def rowWith (F : Set ℕ) (k : ℕ) : ℕ := (pre F (k + 1)).getD k 0

/-- The set of partial sums `r 0 + ... + r k` (`k ≥ 0`) of a sequence `r`. -/
def psums (r : ℕ → ℕ) : Set ℕ := {s : ℕ | ∃ k : ℕ, s = ∑ i ∈ Finset.range (k + 1), r i}

/-- All partial sums occurring in rows `1, ..., n`. -/
noncomputable def forb : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => forb n ∪ psums (rowWith (forb n))

/-- The `n`-th row (`n ≥ 1`) of the greedy infinite quasi-barrycade. -/
noncomputable def row (n : ℕ) : ℕ → ℕ := rowWith (forb (n - 1))

/-- A399907(n) for `n ≥ 2`: the smallest positive integer omitted from the `n`-th row. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ ∀ k : ℕ, row n k ≠ m}

/-- A399908(n): the first element of the `n`-th row. -/
noncomputable def A399908 (n : ℕ) : ℕ := row n 0

theorem main :
    (∀ n : ℕ, 2 ≤ n → ∃! m : ℕ, 0 < m ∧ ∀ k : ℕ, row n k ≠ m) ∧
    (∀ n : ℕ, 4 ≤ n → (a n : ℤ) = (A399908 n : ℤ) - 1) := by
  sorry

end OMA.S_oeis_a399907
