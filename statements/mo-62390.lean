import Mathlib

namespace OMA.S_mo_62390

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

structure HermitianForm (n : ℕ) where
  pair : Mat n → Mat n → ℂ
  add_right : ∀ A B C, pair A (B + C) = pair A B + pair A C
  smul_right : ∀ z : ℂ, ∀ A B, pair A (z • B) = z * pair A B
  conjugate_symmetry : ∀ A B, star (pair A B) = pair B A
  positive : ∀ A, A ≠ 0 → 0 < (pair A A).re

/--
MathOverflow asks whether the diagonal transformed vectors are always pairwise
orthogonal for some invertible change of basis.
https://mathoverflow.net/questions/62390
Formalized by @s66lem.

The span of the linearly independent vectors is identified with the complex
matrices by sending the matrix units to those vectors. The pullback of the
given inner product can be any positive-definite Hermitian form. The
coefficient matrix of the transformed diagonal vector indexed by a has
entries X a i times Y j a, where Y is the inverse of X. Each such matrix is
nonzero, so the positive diagonal norms follow from positive definiteness.
-/
theorem main :
    ∀ n : ℕ, ∀ h : HermitianForm n,
      ∃ X Y : Mat n, X * Y = 1 ∧ Y * X = 1 ∧
        ∀ a b : Fin n, a ≠ b →
          h.pair (Matrix.of fun i j => X a i * Y j a)
            (Matrix.of fun i j => X b i * Y j b) = 0 := by sorry

end OMA.S_mo_62390
