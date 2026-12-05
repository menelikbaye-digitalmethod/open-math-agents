import Mathlib.Analysis.Convex.Hull
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Algebra.BigOperators.Fin

/-!
# intriguing Polytope

Source: https://mathoverflow.net/questions/286132
Credit: @xor2k

The question defines, for a permutation `σ` of `{1, ..., n}`, the block matrix
`M ∈ ℝ^{n² × n²}` whose block `(i, j)` is the matrix unit `E_{σ(i), σ(j)}`, and asks about
the convex hull of these `n!` points. The posing sentences (quoted from the post):

  From this experiment we can deduce that if a point $M$ is from the convex hull then it
  satisfy the equations:
  $\forall i \qquad$ $\sum_{k} (M_{i,i})_{k,k}=1$
  $\forall i \qquad$ the matrix $M_{i,i}$ is diagonal.
  $\forall i \neq j \qquad$ the diagonal of $M_{i,j}$ is zeros.
  $\forall i \neq j \qquad$ $\sum_{k,m}(M_{i,j})_{k,m}=1$
  $\forall i \neq j \quad \forall p \quad$ $\sum_{k}(M_{i,k})_{j,j}=\sum_{k} (M_{i,k})_{j,p}$
  $M$ is symmetric.
  The question is, are they sufficient?

The precise claim stated as `main`: for every `n`, every real `n² × n²` matrix satisfying the
listed equations lies in the convex hull of the permutation points. (The other questions of
the post, an explicit description of the hull and whether it needs exponentially many
inequalities, are not stated.)

Reading choices:
* Indices are `0, ..., n-1` (`Fin n`) instead of `1, ..., n`. A row or column of the big
  matrix is a pair `(i, a)`: block index `i`, index `a` inside the block, so
  `(M_{i,j})_{a,b}` is the entry `M (i, a) (j, b)`.
* The equations are taken exactly as listed, with their quantifier ranges (in particular
  the last family only for `i ≠ j`) and without nonnegativity, which the post does not
  list. The convex hull is Mathlib's `convexHull ℝ` in the real vector space of matrices.
* The post gives no bound on `n` (it reports experiments for `n = 2, 3`), so the claim is
  stated for all `n`.

Remark: the disproof gives a counterexample for `n = 3` that is even entrywise nonnegative
and also satisfies the last family of equations for `i = j`, so it also refutes the weaker
readings with nonnegativity added or with the last family for all `i, j`. The dump of the
page (taken April 2024) contains no answers; later answers were not available.
-/

namespace OMA.S_mo_286132

/-- The point of a permutation `σ`: block `(i, j)` is the matrix unit `E_{σ(i), σ(j)}`,
that is the entry at `((i, a), (j, b))` is `1` if `σ i = a` and `σ j = b`, else `0`. -/
def permPoint (n : ℕ) (σ : Equiv.Perm (Fin n)) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ :=
  Matrix.of fun r s => if σ r.1 = r.2 ∧ σ s.1 = s.2 then 1 else 0

/-- The equations listed in the post, with `(M_{i,j})_{a,b} = M (i, a) (j, b)`. -/
def ListedEquations (n : ℕ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ) : Prop :=
  (∀ i, ∑ k, M (i, k) (i, k) = 1) ∧
  (∀ i a b, a ≠ b → M (i, a) (i, b) = 0) ∧
  (∀ i j, i ≠ j → ∀ k, M (i, k) (j, k) = 0) ∧
  (∀ i j, i ≠ j → ∑ k, ∑ m, M (i, k) (j, m) = 1) ∧
  (∀ i j, i ≠ j → ∀ p, ∑ k, M (i, j) (k, j) = ∑ k, M (i, j) (k, p)) ∧
  M.IsSymm

/-- The listed equations are sufficient: every matrix satisfying them lies in the convex hull
of the permutation points. -/
theorem main : ∀ (n : ℕ) (M : Matrix (Fin n × Fin n) (Fin n × Fin n) ℝ),
    ListedEquations n M → M ∈ convexHull ℝ (Set.range (permPoint n)) := by
  sorry

end OMA.S_mo_286132
