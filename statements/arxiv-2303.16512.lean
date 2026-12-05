import Mathlib

/-!
# Hook length biases and general linear partition inequalities

Source: https://arxiv.org/abs/2303.16512
Credit: @faddat

Let `a*_t(n)` be the total number of hooks of length `t` in all self-conjugate partitions of
`n`, and let `b*_t(n)` be the total number of hooks of length `t` in all partitions of `n` into
distinct odd parts. The abstract says: we conjecture similar biases and asymptotics, as well as
congruences for the number of hooks of fixed length in odd distinct partitions versus
self-conjugate partitions. These are Conjectures 7.2 and 7.3 of the paper.

Conjecture 7.2. For every integer `t ≥ 2` there is an integer `N*_t` such that for all
`n > N*_t` we have `a*_t(n) ≥ b*_t(n)`. Furthermore `a*_t(n) - b*_t(n) → ∞` as `n → ∞`.

Conjecture 7.3. For all `n ≥ 0` and `m ≥ 1` we have `a*_{2m}(n) ≡ 0 (mod 2m)`.

The statement below is the conjunction of the two conjectures.

Formalisation choices.

* A partition of `n` is a `YoungDiagram` (English notation: the cell `(i, j)` is in row `i`,
  column `j`) with `n` cells; `rowLen i` is the `i`-th part and `colLen j` the `j`-th part of
  the conjugate partition; `colLen 0` is the number of parts.
* The hook length of the cell `(i, j)` is arm + leg + 1, that is
  `(rowLen i - j) + (colLen j - i) - 1`. For a cell of the diagram both brackets are at least
  one, so the natural-number subtractions do not truncate.
* Self-conjugate means `μ.transpose = μ`. Distinct odd parts means that the row lengths
  `rowLen i` for `i < colLen 0` (the parts) are odd and pairwise different.
* `a*_t(n)` and `b*_t(n)` count pairs (partition, cell) with the cell in the diagram and of
  hook length `t`. The set of such pairs is finite, so `Nat.card` is the honest count.
* The difference `a*_t(n) - b*_t(n)` is taken in `ℤ`, and divergence to infinity is
  `Filter.Tendsto _ Filter.atTop Filter.atTop`.
* The table of conjectural values of `N*_t` printed after Conjecture 7.2 is not part of the
  conjecture and is not included.

Sanity check (done outside Lean, for `n ≤ 45`): with these definitions the last `n` with
`a*_t(n) < b*_t(n)` is `10, 8, 22, 12, 30, 20` for `t = 2, ..., 7`, exactly the values `N*_t`
in the paper, and `2m ∣ a*_{2m}(n)` holds for all `m ≤ 11`.
-/

namespace OMA.S_arxiv_2303_16512

/-- The hook length of the cell `c = (row, column)` of the Young diagram `μ`. -/
def hook (μ : YoungDiagram) (c : ℕ × ℕ) : ℕ :=
  (μ.rowLen c.1 - c.2) + (μ.colLen c.2 - c.1) - 1

/-- The parts (row lengths) of `μ` are odd and pairwise distinct. -/
def IsDistinctOdd (μ : YoungDiagram) : Prop :=
  (∀ i, i < μ.colLen 0 → Odd (μ.rowLen i)) ∧
    ∀ i j, i < μ.colLen 0 → j < μ.colLen 0 → i ≠ j → μ.rowLen i ≠ μ.rowLen j

/-- The number of hooks of length `t` in all self-conjugate partitions of `n`. -/
noncomputable def aStar (t n : ℕ) : ℕ :=
  Nat.card {p : YoungDiagram × (ℕ × ℕ) //
    p.1.card = n ∧ p.1.transpose = p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t}

/-- The number of hooks of length `t` in all partitions of `n` into distinct odd parts. -/
noncomputable def bStar (t n : ℕ) : ℕ :=
  Nat.card {p : YoungDiagram × (ℕ × ℕ) //
    p.1.card = n ∧ IsDistinctOdd p.1 ∧ p.2 ∈ p.1 ∧ hook p.1 p.2 = t}

/-- Conjectures 7.2 and 7.3: hook length bias and congruences for self-conjugate partitions. -/
theorem main :
    (∀ t : ℕ, 2 ≤ t →
      (∃ N : ℕ, ∀ n : ℕ, N < n → bStar t n ≤ aStar t n) ∧
      Filter.Tendsto (fun n : ℕ => (aStar t n : ℤ) - (bStar t n : ℤ))
        Filter.atTop Filter.atTop) ∧
    (∀ n m : ℕ, 1 ≤ m → 2 * m ∣ aStar (2 * m) n) := by
  sorry

end OMA.S_arxiv_2303_16512
