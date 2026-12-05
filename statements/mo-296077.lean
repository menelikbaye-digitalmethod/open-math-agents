import Mathlib

/-!
# The Krull intersection theorem over a local ring

The question asks whether the Artin-Rees lemma can be derived from the Krull intersection theorem,
which it states for a finitely generated module `M` over a Noetherian ring. Formalized here: the
Krull intersection theorem in its local form: over a Noetherian local ring, for a proper ideal `I`
and a finitely generated module `M`, the intersection of all `Iⁿ M` is zero.

Source: https://mathoverflow.net/questions/296077
-/

namespace OMA.S_mo_296077

theorem main : ∀ (R M : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (I : Ideal R), I ≠ ⊤ → (⨅ i : ℕ, I ^ i • ⊤ : Submodule R M) = ⊥ := by
  sorry

end OMA.S_mo_296077
