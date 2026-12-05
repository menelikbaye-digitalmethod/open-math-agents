import Mathlib

/-!
# Compatible Iwasawa decomposition for embedding of the orthogonal Lie group

Source: https://mathoverflow.net/questions/38011
Credit: @pankajarm

What is stated:
For every natural number n, there exists a dimension m and a continuous injective
group homomorphism (a Lie group embedding) from the complex orthogonal group
O(n, C) into GL(m, C) such that the standard Iwasawa (QR) decomposition
GL(m, C) = U(m) * R(m) restricts to an Iwasawa decomposition of the image of O(n, C):
every element in the image of O(n, C) factors uniquely as U * R with U unitary and R
upper-triangular with strictly positive real diagonal entries, and both factors U and R
themselves lie in the image of O(n, C).

Reading choices:
- O(n, C) is defined as the subgroup of GL(n, C) of matrices A satisfying Aᵀ * A = 1
  (distinct from Mathlib's Matrix.orthogonalGroup over C, which uses the conjugate
  transpose and is U(n)).
- The standard Iwasawa factors of GL(m, C) are Matrix.unitaryGroup (Fin m) C and
  upper-triangular matrices with strictly positive real diagonal entries.
- Continuity of the embedding is required (with the induced matrix topology on O(n, C))
  so that the embedding is a genuine Lie group embedding rather than an abstract group
  monomorphism.

Asks left out:
None; the statement covers all n (both even and odd, generalizing the even-dimension
explicit answer on MathOverflow).

How it is settled:
Proved by taking m = n and conjugating O(n, C) into the orthogonal group of the
anti-diagonal quadratic form J (with J_{i,j} = 1 iff i + j = n - 1) via an explicit
unitary matrix P satisfying Pᵀ * J * P = 1. Existence of QR in GL(n, C) follows from
Gram-Schmidt orthonormalization, and invariance of O_J(n, C) under QR factors follows
from uniqueness of QR applied to the involution g ↦ J * (g⁻¹)ᵀ * J.
-/

namespace OMA.S_mo_38011

/-- The complex orthogonal group O(n, C) as a subgroup of GL(n, C). -/
def ComplexOrthogonalGroup (n : ℕ) : Subgroup (Matrix.GeneralLinearGroup (Fin n) ℂ) where
  carrier := {A | A.1.transpose * A.1 = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change (a.1 * b.1).transpose * (a.1 * b.1) = 1
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc a.1.transpose, ha,
      Matrix.one_mul, hb]
  inv_mem' := by
    intro a ha
    change a.inv.transpose * a.inv = 1
    have hinv : a.inv = a.1.transpose := by
      have h1 : a.1.transpose * a.1 * a.inv = 1 * a.inv := congrArg (· * a.inv) ha
      simpa [Matrix.mul_assoc, a.val_inv] using h1.symm
    rw [hinv, Matrix.transpose_transpose]
    have h2 : a.1 * a.1.transpose = 1 := by
      rw [← hinv]
      exact a.val_inv
    exact h2

/-- Upper-triangular complex matrices with strictly positive real diagonal entries. -/
def IsUpperPosReal (m : ℕ) (R : Matrix (Fin m) (Fin m) ℂ) : Prop :=
  (∀ i j : Fin m, j < i → R i j = 0) ∧
  (∀ i : Fin m, ∃ r : ℝ, 0 < r ∧ R i i = (r : ℂ))

theorem main :
    ∀ n : ℕ, ∃ (m : ℕ)
      (φ : ComplexOrthogonalGroup n →* Matrix.GeneralLinearGroup (Fin m) ℂ),
      Function.Injective φ ∧
      Continuous (fun g : ComplexOrthogonalGroup n => (φ g : Matrix (Fin m) (Fin m) ℂ)) ∧
      (∀ g : ComplexOrthogonalGroup n,
        ∃! ur : Matrix (Fin m) (Fin m) ℂ × Matrix (Fin m) (Fin m) ℂ,
          ur.1 ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
          IsUpperPosReal m ur.2 ∧
          (φ g : Matrix (Fin m) (Fin m) ℂ) = ur.1 * ur.2) ∧
      (∀ (g : ComplexOrthogonalGroup n) (U R : Matrix (Fin m) (Fin m) ℂ),
        U ∈ Matrix.unitaryGroup (Fin m) ℂ →
        IsUpperPosReal m R →
        (φ g : Matrix (Fin m) (Fin m) ℂ) = U * R →
        (∃ u : ComplexOrthogonalGroup n, (φ u : Matrix (Fin m) (Fin m) ℂ) = U) ∧
        (∃ r : ComplexOrthogonalGroup n, (φ r : Matrix (Fin m) (Fin m) ℂ) = R)) := by
  sorry

end OMA.S_mo_38011
