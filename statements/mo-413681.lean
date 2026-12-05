import Mathlib

/-!
# A question about infinite product of Baire and meager spaces

Source: https://mathoverflow.net/questions/413681 (Gabriel Medina, 12 January 2022)
Credit: @sobrien032

> Proposition 1: For any space $X$ and an infinite cardinal $\kappa$, the product $X^{\kappa}$ is either meager or a Baire space.

`main` states the affirmative answer.

Medina identifies the proposition as Lemma 4.2 of the paper at
https://doi.org/10.1090/proc/15271.

Conventions:
* `ι` is an arbitrary infinite index type representing the cardinal `κ`. The function
  type `ι → X` has Mathlib's product topology.
* `X` is any topological space, including the empty space, with no separation assumption.
* The whole product is meager when its universal set satisfies `IsMeagre`. The other
  alternative is Mathlib's `BaireSpace`, and the disjunction is inclusive.
* The Banach–Mazur game discussion proposes a proof method. The comment about the
  Baire category theorem asks about a step in the cited proof. Both are omitted
  because the question's stated proposition is the dichotomy itself.
-/

namespace OMA.S_mo_413681

theorem main : ∀ (X : Type*) (ι : Type*) [TopologicalSpace X] [Infinite ι],
    IsMeagre (Set.univ : Set (ι → X)) ∨ BaireSpace (ι → X) := by
  sorry

end OMA.S_mo_413681
