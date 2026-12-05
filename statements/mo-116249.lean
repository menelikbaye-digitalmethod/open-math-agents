import Mathlib

namespace OMA.S_mo_116249

/-- The intrinsic Plücker quadrics, written with the exchanged vector in the same slot. -/
def Plucker {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ}
    (p : M [⋀^Fin d]→ₗ[R] R) : Prop :=
  ∀ (u v : Fin d → M) (j : Fin d) (x : M),
    p v * p (Function.update u j x) =
      ∑ i, p (Function.update v i x) * p (Function.update u j (v i))

/-- Functor of points on each standard open of the projective exterior power.
The value on the indexing tuple trivializes the universal quotient line. -/
theorem main :
    ∀ (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]
      (d : ℕ) (p : M [⋀^Fin d]→ₗ[R] R) (v : Fin d → M), p v = 1 →
      (Plucker p ↔ ∃ q : M →ₗ[R] (Fin d → R), Function.Surjective q ∧
        ∀ w : Fin d → M, p w = (Matrix.of (q ∘ w)).det) := by
  sorry

end OMA.S_mo_116249
