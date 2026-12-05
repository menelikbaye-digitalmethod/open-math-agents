import Mathlib

/-!
# Sylow's existence theorem

Source: https://mathoverflow.net/questions/460712

The question asks for a representation-theoretic proof of Sylow's existence theorem: a finite group G
has a p-subgroup P whose index |G : P| is not divisible by p. The statement formalized is the theorem itself.
-/

namespace OMA.S_mo_460712

theorem main : ∀ (G : Type*) [Group G] [Finite G] (p : ℕ), p.Prime →
    ∃ P : Subgroup G, IsPGroup p P ∧ ¬ p ∣ P.index := by
  sorry
end OMA.S_mo_460712
