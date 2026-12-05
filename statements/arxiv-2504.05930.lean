import Mathlib

/-!
# Only two full-dimensional thick te-interlaces

Source: https://arxiv.org/abs/2504.05930 (P. Chervet, R. Grappe, M. Vallée, "Totally equimodular
matrices: decomposition and triangulation", 2025), Conjecture 3.8.
Credit: @lightsmite

The source (Section 1): an `m × n` matrix is *equimodular* if it has full row rank and all its
nonzero `m × m` determinants have the same absolute value; a matrix is *totally equimodular* if
every set of linearly independent rows forms an equimodular matrix. Section 2: a set of vectors is
identified with the matrix whose rows are those vectors; a linearly independent set is
*full-dimensional* when it spans `ℝⁿ`, i.e. its matrix is square and invertible; a subset `X` of
`A` is proper when `∅ ≠ X ⊊ A`; the *equideterminant* of an equimodular `m × n` matrix is the
absolute value of any of its nonzero `m × m` determinants; *resigning* is multiplying some rows or
columns by `-1`. Section 3.2: a linearly independent set of `0, ±1` vectors is a
* *te-set* if its matrix is totally equimodular, a *tu-set* if its matrix is totally unimodular,
* *te-lace* if it is a te-set, not a tu-set, and all its proper subsets are tu-sets,
* *te-interlace* if it is a te-set, not a tu-set, and each pair of vectors is a te-lace;
a te-interlace of size `ℓ` is *thick* if its equideterminant is `2 ^ ℓ`.

Conjecture 3.8 (Chervet–Grappe–Vallée, 2025): "There are only two full-dimensional thick
te-interlaces, up to resigning or permuting rows and columns:" the `4 × 4` matrix `M₄` and the
`6 × 6` matrix `M₆` below (copied from the LaTeX source of the paper). It is supported by a
computer search showing that there are no thick te-interlaces of size 8.

Formalization notes:
* Vectors are integer vectors (entries `0, ±1`); a set of `ℓ` vectors in `ℝⁿ` is an `ℓ × n`
  integer matrix with rows indexed by `Fin ℓ`, and a subset of it is a row selection
  `A.submatrix f id` with `f` injective. Linear independence is over `ℚ` (equivalently `ℝ`).
  The pair `{Aᵢ, Aⱼ}` (`i ≠ j`) is `A.submatrix ![i, j] id`.
* Total unimodularity is Mathlib's `Matrix.IsTotallyUnimodular` (every square submatrix has
  determinant `0` or `±1`).
* A full-dimensional te-interlace of size `ℓ` is square `ℓ × ℓ`, and its only `ℓ × ℓ`
  determinant is `det A`, so thickness is `|det A| = 2 ^ ℓ`.
* "Up to resigning or permuting rows and columns": `B` is equivalent to `A` if
  `B i j = ε i * δ j * A (σ i) (τ j)` for bijections `σ, τ` and signs `ε, δ`. The bijections run
  between `Fin m` and `Fin n`, so matrices of different sizes are never equivalent.
* "There are only two" is stated as a characterization: a square integer matrix is a
  full-dimensional thick te-interlace if and only if it is equivalent to `M₄` or to `M₆` (the two
  are inequivalent, having different sizes). The "if" direction is a finite check (`M₄`, `M₆`
  are thick te-interlaces and the notion is invariant under resigning and permuting); the open
  content is the "only if" direction.
* Checked numerically (Python, same definitions): `M₄` and `M₆` are full-dimensional thick
  te-interlaces (`det M₄ = 16`, `det M₆ = -64`); among all `±1` matrices of size `ℓ ≤ 5`
  (normalized by resigning) the only full-dimensional thick te-interlaces have size 4 and all are
  equivalent to `M₄`. (In a full-dimensional te-interlace all rows share one support, so every
  entry is `±1`.)
-/

namespace OMA.S_arxiv_2504_05930

open Matrix

/-- All entries are `0`, `1` or `-1`. -/
def IsZeroOneSign {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ i j, A i j = 0 ∨ A i j = 1 ∨ A i j = -1

/-- The rows of `A` are linearly independent (over `ℚ`). -/
def RowsLinIndep {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  LinearIndependent ℚ (fun i : Fin m => fun j : Fin n => (A i j : ℚ))

/-- `A` is equimodular: full row rank, and all nonzero `m × m` determinants have the same
absolute value. -/
def IsEquimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  RowsLinIndep A ∧
    ∀ g g' : Fin m → Fin n, g.Injective → g'.Injective →
      (A.submatrix id g).det ≠ 0 → (A.submatrix id g').det ≠ 0 →
        |(A.submatrix id g).det| = |(A.submatrix id g').det|

/-- `A` is totally equimodular: every set of linearly independent rows forms an equimodular
matrix. -/
def IsTotallyEquimodular {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  ∀ (k : ℕ) (f : Fin k → Fin m), f.Injective → RowsLinIndep (A.submatrix f id) →
    IsEquimodular (A.submatrix f id)

/-- The rows of `A` form a te-set: a linearly independent set of `0, ±1` vectors whose matrix is
totally equimodular. -/
def IsTESet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsZeroOneSign A ∧ RowsLinIndep A ∧ IsTotallyEquimodular A

/-- The rows of `A` form a tu-set: a linearly independent set of `0, ±1` vectors whose matrix is
totally unimodular. -/
def IsTUSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsZeroOneSign A ∧ RowsLinIndep A ∧ A.IsTotallyUnimodular

/-- The rows of `A` form a te-lace: a te-set, not a tu-set, all of whose proper (nonempty)
subsets are tu-sets. -/
def IsTELace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsTESet A ∧ ¬ IsTUSet A ∧
    ∀ (k : ℕ) (f : Fin k → Fin m), f.Injective → 0 < k → k < m → IsTUSet (A.submatrix f id)

/-- The rows of `A` form a te-interlace: a te-set, not a tu-set, in which each pair of vectors
is a te-lace. -/
def IsTEInterlace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) : Prop :=
  IsTESet A ∧ ¬ IsTUSet A ∧ ∀ i j : Fin m, i ≠ j → IsTELace (A.submatrix ![i, j] id)

/-- The rows of the square matrix `A` form a full-dimensional thick te-interlace: a te-interlace
of size `ℓ` spanning `ℝ^ℓ` whose equideterminant `|det A|` is `2 ^ ℓ`. -/
def IsFullDimThickTEInterlace {ℓ : ℕ} (A : Matrix (Fin ℓ) (Fin ℓ) ℤ) : Prop :=
  IsTEInterlace A ∧ |A.det| = 2 ^ ℓ

/-- `B` is obtained from `A` by permuting rows and columns and resigning rows and columns. -/
def IsEquivalent {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (B : Matrix (Fin m) (Fin m) ℤ) :
    Prop :=
  ∃ (σ τ : Fin m ≃ Fin n) (ε δ : Fin m → ℤ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
    (∀ j, δ j = 1 ∨ δ j = -1) ∧ ∀ i j, B i j = ε i * δ j * A (σ i) (τ j)

/-- The first matrix of Conjecture 3.8. -/
def M₄ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1;
     1, -1, -1, 1;
     1, -1, 1, -1;
     1, 1, -1, -1]

/-- The second matrix of Conjecture 3.8. -/
def M₆ : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1, 1, 1, 1, 1, 1;
     1, 1, 1, 1, -1, -1;
     1, 1, 1, -1, -1, 1;
     1, 1, -1, -1, 1, 1;
     1, -1, -1, 1, 1, 1;
     1, -1, 1, 1, 1, -1]

/-- Conjecture 3.8 of arXiv:2504.05930: up to resigning or permuting rows and columns, `M₄` and
`M₆` are the only full-dimensional thick te-interlaces. -/
theorem main :
    ∀ (ℓ : ℕ) (A : Matrix (Fin ℓ) (Fin ℓ) ℤ),
      IsFullDimThickTEInterlace A ↔ (IsEquivalent M₄ A ∨ IsEquivalent M₆ A) := by
  sorry

end OMA.S_arxiv_2504_05930
