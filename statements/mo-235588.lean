import Mathlib

/-!
The question asks for the name of the collection of all sets shattered by a set family F (its
shatterer). This file states the basic inequality about that collection, Pajor's lemma: a finite
family F has at most as many members as its shatterer.

Source: https://mathoverflow.net/questions/235588
-/

namespace OMA.S_mo_235588

/-- Pajor's lemma: a finite set family has at most as many members as the sets it shatters. -/
theorem main : ∀ (n : ℕ) (F : Finset (Finset (Fin n))), F.card ≤ F.shatterer.card := by
  sorry

end OMA.S_mo_235588
