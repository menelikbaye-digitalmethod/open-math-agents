import Mathlib

/-!
# Roots of the characteristic polynomial of a quadratic unit modulo a level

Avner Ash and Dan Yasaki, *Steinberg homology, modular forms, and real quadratic
fields*, Lemma 10.1.
https://arxiv.org/abs/2006.01257

For a unit in the ring of integers of a real quadratic field, use the characteristic
polynomial of multiplication by that unit. A unit modulo the level is a root exactly
when its sum with the norm times its inverse is the trace modulo the level.
-/

namespace OMA.S_arxiv_2006_01257

open NumberField

theorem main : ∀ (E : Type*) [Field E] [NumberField E] [IsTotallyReal E],
    Module.finrank ℚ E = 2 → ∀ (η : (𝓞 E)ˣ) (N : ℕ), 0 < N →
    ∀ (a : (ZMod N)ˣ),
    ((Algebra.lmul ℤ (𝓞 E) (η : 𝓞 E)).charpoly.map (Int.castRingHom (ZMod N))).IsRoot
        (a : ZMod N) ↔
      (a : ZMod N) + (Algebra.norm ℤ (η : 𝓞 E) : ZMod N) * (↑a⁻¹ : ZMod N) =
        (Algebra.trace ℤ (𝓞 E) (η : 𝓞 E) : ZMod N) := by
  sorry

end OMA.S_arxiv_2006_01257
