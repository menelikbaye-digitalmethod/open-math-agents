import Mathlib

/-! # Projection-valued unitary matrices have column sums one
If a matrix is actually unitary and each entry is a self-adjoint idempotent,
then every column sums to one, independently of the row-sum assumption. Hence
such a unitary cannot have only approximate column sums. This does not settle
the relaxed problem if the matrices are not assumed unitary.
Source: https://mathoverflow.net/questions/330312
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_330312

theorem main : ∀ (n : ℕ) (R : Type) [Ring R] [StarRing R]
    (u : Matrix (Fin n) (Fin n) R),
    (∀ i j, star (u i j) = u i j ∧ u i j * u i j = u i j) →
    Matrix.conjTranspose u * u = 1 → ∀ j, ∑ i, u i j = 1 := by sorry

end OMA.S_mo_330312