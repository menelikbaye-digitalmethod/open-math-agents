import Mathlib

/-!
# A binomial-coefficient determinant equal to 1

Source: https://arxiv.org/abs/1906.02623 (Michele D'Adderio, Alessandro Iraci, Anna Vanden Wyngaerd,
Theta operators, refined Delta conjectures, and coinvariants; the unnumbered Lemma in the section
About the touching version, subsection Proof of the generalized shuffle conjecture)

> For n ≥ 1, det ‖binom(r+s, r)‖_{0 < r ≤ n, 0 ≤ s < n} = 1.

What is stated: exactly the lemma, for every n ≥ 1: the n × n integer matrix whose rows are
indexed by r = 1, ..., n and whose columns are indexed by s = 0, ..., n − 1, with entry
binom(r+s, r), has determinant 1.

Conventions: rows and columns are indexed by `Fin n`; row index `i` stands for r = i + 1 and
column index `j` stands for s = j, so the entry is `Nat.choose (i + 1 + j) (i + 1)`, cast to ℤ;
`Matrix.det` is the usual determinant over ℤ.
-/

namespace OMA.S_arxiv_1906_02623

/-- The matrix `‖binom(r+s, r)‖` with `0 < r ≤ n` (row `i` is `r = i + 1`) and `0 ≤ s < n`
(column `j` is `s = j`). -/
def binomMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (((i : ℕ) + 1 + (j : ℕ)).choose ((i : ℕ) + 1) : ℤ)

theorem main : ∀ n : ℕ, 1 ≤ n → (binomMatrix n).det = 1 := by
  sorry

end OMA.S_arxiv_1906_02623
