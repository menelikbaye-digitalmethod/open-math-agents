import Mathlib

/-!
The question asks whether two generalizations of Pólya enumeration can be combined. Both rest on the
counting lemma stated here, Burnside's lemma: for a finite group G acting on X,
Σ_{g ∈ G} |Fix(g)| = |X/G| · |G|, so the number of orbits is the average number of fixed points.

Source: https://mathoverflow.net/questions/309838
-/

namespace OMA.S_mo_309838

/-- Burnside's lemma. -/
theorem main : ∀ (G X : Type) [Group G] [MulAction G X] [Fintype G]
    [∀ g : G, Fintype (MulAction.fixedBy X g)] [Fintype (Quotient (MulAction.orbitRel G X))],
    ∑ g : G, Fintype.card (MulAction.fixedBy X g) =
      Fintype.card (Quotient (MulAction.orbitRel G X)) * Fintype.card G := by
  sorry

end OMA.S_mo_309838
