import Mathlib

namespace OMA.S_mo_203357

def prefixNonsingular {K : Type*} [Field K] {n : ℕ}
    (H : Matrix (Fin 20) (Fin n) K) : Prop :=
  ∀ (d : ℕ) (hd : d ≤ 20) (c : Fin d ↪ Fin n),
    (H.submatrix (Fin.castLE hd) c).det ≠ 0

theorem main : ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ),
    (∃ H : Matrix (Fin 20) (Fin n) K, prefixNonsingular H) ↔ n ≤ Fintype.card K := by
  sorry

end OMA.S_mo_203357
