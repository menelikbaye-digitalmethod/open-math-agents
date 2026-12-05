import Mathlib

namespace OMA.S_mo_344894

def matVecMul {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {n : ℕ} (P : Matrix (Fin n) (Fin n) R) (T : Fin n → M) : Fin n → M :=
  fun i => ∑ j, P i j • T j

theorem main :
    ∀ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
      {n : ℕ} (P : Matrix (Fin n) (Fin n) R),
      Matrix.det P ≠ 0 →
      (∀ p : R, p ≠ 0 → ∀ T : M, ∃ S : M, T = p • S) →
      ∀ T : Fin n → M, ∃ S : Fin n → M, T = matVecMul P S := by
  sorry

end OMA.S_mo_344894
