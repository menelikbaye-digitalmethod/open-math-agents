import Mathlib

/-!
# Garnir elements basic question: a step in the proof of Sagan's Proposition 2.6.3

Source: https://mathoverflow.net/questions/473264

Sagan, The symmetric group, Proposition 2.6.3: take subsets `A` and `B` of the entries of the
`j`th and `(j+1)`st columns of a tableau `t`. If `|A ∪ B|` exceeds the number of elements in
column `j` of `t`, then the Garnir element `g_{A,B}` kills the polytabloid `e_t`. The proof begins
with an arbitrary `σ ∈ C_t` (the column stabilizer of `t`) and asserts that, by the hypothesis on
`|A ∪ B|`, there are `a, b ∈ A ∪ B` lying in the same row of the tableau `σ t`. The question asks
why this is true: the asker sees it for `t` itself, but worries that applying `σ` moves the
elements `a, b` out of `A ∪ B`. The claim formalized here is exactly this step, under the
hypothesis of the proposition:

> for every tableau `t`, every `j`, all subsets `A` of column `j` and `B` of column `j + 1`
> of `t` with `|A ∪ B| > (number of elements in column j of t)`, and every `σ ∈ C_t`, there are
> two different elements `a, b ∈ A ∪ B` that lie in the same row of `σ t`.

Not formalized: the Garnir element `g_{A,B}`, the polytabloid `e_t` and the conclusion
`g_{A,B} e_t = 0` of the proposition. The question asks only about the step above.

Conventions and reading choices:
* A shape is a Mathlib `YoungDiagram` `μ` (the Ferrers diagram of a partition: rows and columns
  have weakly decreasing lengths). Its cells are the pairs `(row, column)`, both counted from `0`.
  Sagan counts columns from `1`, so his columns `j` and `j + 1` are columns `j - 1` and `j` here.
  The claim is stated for every natural number `j` and the adjacent columns `j` and `j + 1` in
  the numbering from `0`, which covers every pair of adjacent columns of every tableau (if
  column `j + 1` lies beyond the diagram, then `B` is empty).
* A tableau of shape `μ` with `n` cells is a bijection `t` from the cells of `μ` to the entries
  `Fin n = {0, ..., n - 1}` (Sagan uses `1, ..., n`, a relabelling that changes nothing). It is an
  arbitrary filling: no condition such as increasing rows or columns is imposed. The size `n` is
  quantified over; a tableau exists only when `n` is the number of cells of `μ`.
* `Equiv.Perm (Fin n)` is the symmetric group `S_n`. For `σ ∈ S_n` the tableau `σ t` replaces
  every entry `x` of `t` by `σ x`: the entry of `σ t` in cell `c` is `σ (t c)` (this is `t.trans σ`).
* Column `k` of `t` means the set of entries of `t` lying in column `k`. The number of elements
  in column `j` of `t` is the cardinality of that set.
* `C_t` is the column stabilizer of `t`: the permutations `σ` that permute the entries of each
  column of `t` among themselves, that is `σ` maps the set of entries of column `k` onto itself,
  for every `k`.
* `a` and `b` are in the same row of `σ t` when the cells of `σ t` holding `a` and `b` have the
  same row index. The two elements are required to be different (for `a = b` the claim would be
  empty, and the proof of the proposition needs the transposition `(a b)` in `S_{A ∪ B}`).
-/

namespace OMA.S_mo_473264

/-- A Young tableau of shape `μ` with `n` cells: a bijection from the cells `(row, column)`
(counted from `0`) of the Young diagram `μ` to the entries `0, ..., n - 1`. The entry of the
tableau `t` in the cell `c` is `t c`. -/
abbrev Tableau (μ : YoungDiagram) (n : ℕ) : Type := {c : ℕ × ℕ // c ∈ μ} ≃ Fin n

/-- The cell `(row, column)` of `μ` that holds the entry `x` of the tableau `t`. -/
def cellOf {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (x : Fin n) : ℕ × ℕ :=
  (t.symm x).1

/-- The index of the row of `t` that contains the entry `x`. -/
def rowOf {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (x : Fin n) : ℕ :=
  (cellOf t x).1

/-- The index of the column of `t` that contains the entry `x`. -/
def colOf {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (x : Fin n) : ℕ :=
  (cellOf t x).2

/-- Column `k` of the tableau `t`: the set of entries of `t` that lie in column `k`. -/
def column {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun x => colOf t x = k

/-- The tableau `σ t` obtained from `t` by replacing every entry `x` by `σ x`: the entry of
`σ t` in the cell `c` is `σ (t c)`. -/
def actOn {μ : YoungDiagram} {n : ℕ} (σ : Equiv.Perm (Fin n)) (t : Tableau μ n) : Tableau μ n :=
  t.trans σ

/-- The column stabilizer `C_t` of `t`: the permutations `σ` of the entries that permute the
entries of each column of `t` among themselves, i.e. `σ` maps the set of entries of column `k`
onto itself for every `k`. -/
def colStab {μ : YoungDiagram} {n : ℕ} (t : Tableau μ n) : Set (Equiv.Perm (Fin n)) :=
  {σ | ∀ k : ℕ, (column t k).image σ = column t k}

/-- The step in the proof of Sagan's Proposition 2.6.3: if `A` and `B` are subsets of columns
`j` and `j + 1` of `t` and `|A ∪ B|` exceeds the number of elements in column `j` of `t`, then
for every `σ ∈ C_t` there are two different elements `a, b ∈ A ∪ B` in the same row of `σ t`. -/
theorem main :
    ∀ (μ : YoungDiagram) (n : ℕ) (t : Tableau μ n) (j : ℕ) (A B : Finset (Fin n)),
      A ⊆ column t j → B ⊆ column t (j + 1) → (column t j).card < (A ∪ B).card →
      ∀ σ ∈ colStab t,
        ∃ a ∈ A ∪ B, ∃ b ∈ A ∪ B, a ≠ b ∧ rowOf (actOn σ t) a = rowOf (actOn σ t) b := by
  sorry

end OMA.S_mo_473264
