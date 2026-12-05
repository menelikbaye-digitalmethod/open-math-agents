import Mathlib

/-!
# Maximum growth factor of Gaussian elimination with complete pivoting, divided by n, tends to infinity

Source: https://arxiv.org/abs/2303.04892
Credit: Sudharsan Rajendiran

Edelman and Urschel (arXiv:2303.04892) study the maximum growth factor g(n) of Gaussian
elimination with complete pivoting over real n × n matrices. They prove that the lim sup of
g(n)/n is at least 3.317, and write that, in contrast to the old conjecture that growth might
never be bigger than n, it seems likely that g(n)/n goes to infinity as n → ∞. This file states
that conjectured claim: g(n)/n → ∞.

Conventions. Matrices are functions `ℕ → ℕ → ℝ`, of which only the entries with indices `< n`
matter (0-indexed). `red A k` is the matrix after k elimination steps without row or column
swaps: `red A 0 = A`, and step k replaces a(i,j) by a(i,j) - a(i,k) a(k,j) / a(k,k) for
i, j > k. A matrix is completely pivoted (`IsCP n A`) if at every step k < n the pivot a(k,k) of
`red A k` is nonzero and has the largest absolute value in the active block
k ≤ i, j < n; every nonsingular matrix becomes completely pivoted after the row and column
permutations chosen by complete pivoting, so the maximum growth over completely pivoted
matrices is the maximum growth of complete pivoting. The growth factor is
max over k, i, j (k ≤ i, j < n) of |a(i,j) after k steps|, divided by max over i, j < n of |a(i,j)|.
`maxGrowth n` is the supremum of the growth factors over all completely pivoted real n × n
matrices (this set is bounded by Wilkinson's classical bound).
-/

namespace OMA.S_arxiv_2303_04892

/-- One elimination step with pivot (k, k): entries with i, j > k become
a(i,j) - a(i,k) a(k,j) / a(k,k); all other entries are kept. -/
noncomputable def step (A : ℕ → ℕ → ℝ) (k : ℕ) : ℕ → ℕ → ℝ :=
  fun i j => if k < i ∧ k < j then A i j - A i k * A k j / A k k else A i j

/-- The matrix after k elimination steps (pivots (0,0), ..., (k-1,k-1)). -/
noncomputable def red (A : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => A
  | k + 1 => step (red A k) k

/-- Complete pivoting picks the diagonal pivot at every step: it is nonzero and of maximal
absolute value in the active block of the n × n matrix. -/
def IsCP (n : ℕ) (A : ℕ → ℕ → ℝ) : Prop :=
  ∀ k < n, red A k k k ≠ 0 ∧
    ∀ i j, k ≤ i → i < n → k ≤ j → j < n → |red A k i j| ≤ |red A k k k|

/-- The growth factor: largest absolute value of an entry of any intermediate active block,
divided by the largest absolute value of an entry of the n × n matrix. -/
noncomputable def growth (n : ℕ) (A : ℕ → ℕ → ℝ) : ℝ :=
  sSup {x : ℝ | ∃ k i j : ℕ, k ≤ i ∧ k ≤ j ∧ i < n ∧ j < n ∧ x = |red A k i j|} /
    sSup {x : ℝ | ∃ i j : ℕ, i < n ∧ j < n ∧ x = |A i j|}

/-- The maximum growth factor of complete pivoting over real n × n matrices. -/
noncomputable def maxGrowth (n : ℕ) : ℝ :=
  sSup {g : ℝ | ∃ A : ℕ → ℕ → ℝ, IsCP n A ∧ g = growth n A}

/-- Conjecture: the maximum growth factor of complete pivoting divided by n tends to infinity. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => maxGrowth n / (n : ℝ)) Filter.atTop Filter.atTop := by
  sorry

end OMA.S_arxiv_2303_04892
