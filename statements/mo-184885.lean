import Mathlib

/-! Original question: https://mathoverflow.net/questions/184885 -/
namespace OMA.S_mo_184885

/-- The non-scalar coordinates of a two-by-two matrix. Together with its bottom right
entry they give linear coordinates in every characteristic. -/
def diff {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) := A 0 0 - A 1 1

theorem main : ∀ (R : Type) [CommRing R] (ι : Type) (A : ι → Matrix (Fin 2) (Fin 2) R) (δ : ι → R),
  ((∀ i j, A i * A j = A j * A i) ∧ (∀ i, (A i).det = δ i)) ↔
    ((∀ i j, diff (A i) * A j 0 1 = diff (A j) * A i 0 1 ∧
      diff (A i) * A j 1 0 = diff (A j) * A i 1 0 ∧
      A i 0 1 * A j 1 0 = A j 0 1 * A i 1 0) ∧
      ∀ i, (A i 1 1)^2 + A i 1 1 * diff (A i) - A i 0 1 * A i 1 0 = δ i) := by
  sorry

end OMA.S_mo_184885
