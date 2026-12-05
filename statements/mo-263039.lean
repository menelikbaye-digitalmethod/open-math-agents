import Mathlib

/-!
# Flatness of $Hom_R(M,M)$

Source: https://mathoverflow.net/questions/263039
Credit: @marcusbuffett
-/

namespace OMA.S_mo_263039

open scoped BigOperators

/-- Flatness is equivalent to a finite syzygy condition on relations between
endomorphisms. The scalar relations on the right are independent of the underlying module. -/
theorem main : ∀ {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M],
    Module.Flat R (M →ₗ[R] M) ↔
      ∀ (n : ℕ) (r : Fin n → R) (T : Fin n → M →ₗ[R] M),
        (∀ x : M, ∑ i, r i • T i x = 0) →
        ∃ (k : ℕ) (a : Fin n → Fin k → R) (U : Fin k → M →ₗ[R] M),
          (∀ j, ∑ i, r i * a i j = 0) ∧
          (∀ i (x : M), T i x = ∑ j, a i j • U j x) := by
  sorry

end OMA.S_mo_263039
