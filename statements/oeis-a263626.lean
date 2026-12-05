import Mathlib

/-!
# OEIS A263626: inequivalent self-complementary Seidel matrices

Source: https://oeis.org/A263626
Credit: Sudharsan Rajendiran

A263626(n) (offset 1) is the number of inequivalent self-complementary Seidel matrices of order `n`.
The entry records a conjecture due to Peter Luschny: `a(n) = Sum_{k=0}^{n(n-1)/2} (-1)^k T(n,k)`,
where `T(n,k)` = A341941(n,k) is the number of unlabeled even graphs with `n` vertices and `k`
edges (that is, the n-th row polynomial of A341941 evaluated at `x = -1`). We state this for `n ≥ 1`.

Conventions (following the entry): a Seidel matrix of order `n` is a symmetric integer matrix with
zero diagonal and off-diagonal entries `1` or `-1`. Two Seidel matrices `S`, `T` are equivalent when
`S = P T Pᵀ` for a signed permutation matrix `P`, i.e. there are a permutation `σ` and signs `ε i`
with `S i j = ε i * ε j * T (σ i) (σ j)`; `S` is self-complementary when `S` is equivalent to `-S`.
`a n` counts the equivalence classes (as sets of Seidel matrices) of self-complementary ones.
An even graph is a simple graph on `Fin n` all of whose degrees are even; `T n k` counts the
isomorphism classes (as sets of graphs) of even graphs with `k` edges.
-/

namespace OMA.S_oeis_a263626

/-- `S` is a Seidel matrix: symmetric, zero diagonal, off-diagonal entries `1` or `-1`. -/
def IsSeidel {n : ℕ} (S : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∀ i j, S i j = S j i ∧ (i = j → S i j = 0) ∧ (i ≠ j → S i j = 1 ∨ S i j = -1)

/-- `S = P T Pᵀ` for a signed permutation matrix `P`. -/
def SEquiv {n : ℕ} (S T : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∃ ε : Fin n → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
    ∀ i j, S i j = ε i * ε j * T (σ i) (σ j)

/-- A263626(n): the number of equivalence classes of self-complementary Seidel matrices of
order `n`. -/
noncomputable def a (n : ℕ) : ℕ :=
  Set.ncard {C : Set (Matrix (Fin n) (Fin n) ℤ) | ∃ S, IsSeidel S ∧ SEquiv S (-S) ∧
    C = {T | IsSeidel T ∧ SEquiv S T}}

/-- A341941(n,k): the number of unlabeled even graphs with `n` vertices and `k` edges. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {C : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n),
    (∀ v, Even (G.neighborSet v).ncard) ∧ G.edgeSet.ncard = k ∧ C = {H | Nonempty (G ≃g H)}}

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = ∑ k ∈ Finset.range (n * (n - 1) / 2 + 1), (-1) ^ k * (T n k : ℤ) := by
  sorry

end OMA.S_oeis_a263626
