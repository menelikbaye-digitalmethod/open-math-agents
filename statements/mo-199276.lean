import Mathlib

namespace OMA.S_mo_199276

def hankel {R : Type*} (n : ℕ) (a : ℕ → R) : Matrix (Fin (n+1)) (Fin (n+1)) R :=
  fun i j => a (i.val + j.val + 1)

theorem main : ∀ (R : Type) [CommRing R] (n : ℕ) (a : ℕ → R),
    IsUnit (hankel n a) ↔
      (∃ x, (hankel n a).mulVec x = Pi.single 0 1) ∧
      (∃ y, (hankel n a).mulVec y = fun i => a i.val) := by
  sorry

end OMA.S_mo_199276
