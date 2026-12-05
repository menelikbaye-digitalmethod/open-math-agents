import Mathlib

/-!
# A054688: Number of nonnegative integer n X n matrices with sum of elements equal to n; polynomial symmetric functions of matrix of order n.

Source: https://oeis.org/A054688
Credit: @jsnider3

Formalizes the conjecture recorded in OEIS A054688 (Wouter Meeussen, Feb 02 2025):
`Conjecture: a(n) equals the sum of squares of the number of semistandard Young tableaux over all partitions of n.`

Note for reviewers and provers: this identity is expected to follow from the RSK correspondence
(Knuth 1970), which puts nonnegative integer matrices with row sums alpha and column sums beta in
bijection with pairs of semistandard tableaux of a common shape and contents alpha and beta;
summing over all alpha and beta with entries indexed by {1, ..., n} gives the right-hand side.
Mathlib does not contain RSK.

Conventions:
* The sequence has offset 0 (data 1, 1, 10, 165, 3876, 118755, ...).
* `a n` is defined directly from the OEIS name as `Nat.card` of the finite type of `n x n`
  nonnegative integer matrices (`Matrix (Fin n) (Fin n) ℕ`) whose entries sum to `n`. For `n = 0`,
  there is a unique empty `0 x 0` matrix with sum `0`, giving `a 0 = 1`.
* Partitions of `n` are enumerated by Mathlib's `Nat.Partition n`. `toDiagram p` converts a
  partition `p : Nat.Partition n` to its `YoungDiagram` by sorting `p.parts` in weakly decreasing
  order and applying `YoungDiagram.ofRowLens`.
* Semistandard Young tableaux of shape `μ` with alphabet size `n` are represented using Mathlib's
  `SemistandardYoungTableau μ` with entries in `{0, ..., n - 1}` (i.e., `∀ c ∈ μ, T c.1 c.2 < n`),
  which is in bijection (via adding 1 on cells of `μ`) with the alphabet `{1, ..., n}`. For
  `n = 0`, the unique partition of `0` has the empty diagram `⊥` and a unique all-zero tableau,
  giving `1^2 = 1 = a 0`. Both types counted by `Nat.card` are finite.
-/

namespace OMA.S_oeis_a054688

/-- The n-th term of A054688 (offset 0): the number of nonnegative integer `n x n` matrices
whose entries sum to `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Nat.card {M : Matrix (Fin n) (Fin n) ℕ // ∑ i : Fin n, ∑ j : Fin n, M i j = n}

/-- The `YoungDiagram` corresponding to a partition `p : Nat.Partition n`. -/
def toDiagram {n : ℕ} (p : Nat.Partition n) : YoungDiagram :=
  YoungDiagram.ofRowLens (p.parts.sort (· ≥ ·)) (p.parts.pairwise_sort (· ≥ ·)).sortedGE

/-- The number of semistandard Young tableaux of shape `μ` with entries in `{0, ..., n - 1}`. -/
noncomputable def ssytCount (n : ℕ) (μ : YoungDiagram) : ℕ :=
  Nat.card {T : SemistandardYoungTableau μ // ∀ c ∈ μ, T c.1 c.2 < n}

/-- The conjecture recorded in A054688. -/
theorem main :
    ∀ n : ℕ, a n = ∑ p : Nat.Partition n, (ssytCount n (toDiagram p)) ^ 2 := by
  sorry

end OMA.S_oeis_a054688
