import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-!
# flatness and derived completion

Source: https://mathoverflow.net/questions/198735

For a commutative non-Noetherian local ring `A`, the question asks whether the canonical
map from `A` to `R⁰ limₙ (A / 𝔪 ^ n)` is faithfully flat, where `𝔪` is the maximal ideal.
Inverse limit on inverse systems of modules is left exact, so its zeroth right derived
functor is the ordinary inverse limit. The quotients and the canonical map give this limit
its adic completion algebra structure, represented by `AdicCompletion` and `algebraMap`.
-/

namespace OMA.S_mo_198735

universe u

/-- Is the maximal-ideal completion map of every non-Noetherian local ring faithfully flat? -/
theorem main : ∀ (A : Type u) [CommRing A] [IsLocalRing A],
    ¬ IsNoetherianRing A →
      (algebraMap A (AdicCompletion (IsLocalRing.maximalIdeal A) A)).FaithfullyFlat := by sorry

end OMA.S_mo_198735
