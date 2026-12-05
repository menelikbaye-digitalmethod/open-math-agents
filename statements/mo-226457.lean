import Mathlib

namespace OMA.S_mo_226457

open Polynomial

universe u

theorem main : ∀ (R : Type u) [CommRing R] (f : R[X]),
    (∀ M : Ideal R[X], (M.IsMaximal ∧ f ∈ M) ↔
      ∃ (K : Type u) (_ : Field K) (ι : R →+* K) (x : K),
        Function.Surjective (eval₂RingHom ι x) ∧
        eval₂RingHom ι x f = 0 ∧ M = RingHom.ker (eval₂RingHom ι x)) ∧
    (∀ g : R[X], (∀ M : Ideal R[X], M.IsMaximal → f ∈ M → g ∈ M) ↔
      ∀ a : R[X], ∃ b : R[X], f ∣ b * (1 + a * g) - 1) := by sorry

end OMA.S_mo_226457
