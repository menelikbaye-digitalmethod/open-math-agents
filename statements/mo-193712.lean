import Mathlib

/-!
# A lower bound for covering an orbit

The question observes that a set H whose translates of a transversal cover
all of Ω must have size at least the largest orbit. This is the corresponding
bound for one orbit: if the images of j under H cover those under G, then
|G·j| ≤ |H|. No group-closure assumptions are needed for this inequality.

Source: https://mathoverflow.net/questions/193712
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_193712

theorem main : ∀ n : ℕ, ∀ (G H : Finset (Equiv.Perm (Fin n))) (j : Fin n),
    (∀ g ∈ G, ∃ h ∈ H, h j = g j) →
    (G.image fun g => g j).card ≤ H.card := by sorry

end OMA.S_mo_193712