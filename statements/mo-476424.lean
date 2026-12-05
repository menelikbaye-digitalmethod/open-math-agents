import Mathlib

/-!
# Bisymmetric Hadamard matrices

Source: https://mathoverflow.net/questions/476424
Credit: @marcusbuffett

Question (MathOverflow 476424, 2024). An `n × n` Hadamard matrix is a matrix with entries `1` or
`-1` whose rows are mutually orthogonal. A bisymmetric matrix is a square matrix that is
symmetric about both of its two longest diagonals. It is conjectured that a symmetric Hadamard
matrix of order `n` exists whenever a Hadamard matrix of order `n` does. What can be said about
bisymmetric Hadamard matrices: which orders admit one?

The answers point out that bisymmetric Hadamard matrices exist of orders `1`, `4` and `36` (the
last one from a Latin square of order `6`), and that the Kronecker product of two bisymmetric
Hadamard matrices is again one, so that orders `4 ^ a * 36 ^ b` all occur.

`main` states these conclusions: there is no bisymmetric Hadamard matrix of order `2` (although
Hadamard matrices of order `2` exist), and for all `a b : ℕ` there is a bisymmetric Hadamard
matrix of order `4 ^ a * 36 ^ b`.

Conventions:
* Matrices of order `n` are indexed by `Fin n` and have integer entries.
* Hadamard: every entry is `1` or `-1`, and `H * Hᵀ = n • 1` (rows mutually orthogonal).
* Bisymmetric: `H i j = H j i` (symmetry about the main diagonal) and
  `H i j = H (n - 1 - j) (n - 1 - i)` (symmetry about the anti-diagonal), written with `Fin.rev`.
-/

namespace OMA.S_mo_476424

/-- `H` is a Hadamard matrix of order `n`. -/
def IsHadamard (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = 1 ∨ H i j = -1) ∧
    H * H.transpose = (n : ℤ) • (1 : Matrix (Fin n) (Fin n) ℤ)

/-- `H` is symmetric about both its main diagonal and its anti-diagonal. -/
def IsBisymmetric (n : ℕ) (H : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  (∀ i j, H i j = H j i) ∧ (∀ i j, H i j = H (Fin.rev j) (Fin.rev i))

/-- No bisymmetric Hadamard matrix of order `2` exists, and one of order `4 ^ a * 36 ^ b` exists
for all `a b : ℕ`. -/
theorem main : (¬ ∃ H : Matrix (Fin 2) (Fin 2) ℤ, IsHadamard 2 H ∧ IsBisymmetric 2 H) ∧
    ∀ a b : ℕ, ∃ H : Matrix (Fin (4 ^ a * 36 ^ b)) (Fin (4 ^ a * 36 ^ b)) ℤ,
      IsHadamard (4 ^ a * 36 ^ b) H ∧ IsBisymmetric (4 ^ a * 36 ^ b) H := by
  sorry

end OMA.S_mo_476424
