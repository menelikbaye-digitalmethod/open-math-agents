import Mathlib

/-!
The question asks for a proof of the Artin–Rees lemma and the Krull intersection theorem motivated
by blowups. This file states Krull's intersection theorem: in a noetherian local ring with maximal
ideal m, the intersection of all powers mⁿ is zero.

Source: https://mathoverflow.net/questions/404084
-/

namespace OMA.S_mo_404084

/-- Krull's intersection theorem for noetherian local rings. -/
theorem main : ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R],
    ⨅ n : ℕ, IsLocalRing.maximalIdeal R ^ n = ⊥ := by
  sorry

end OMA.S_mo_404084
