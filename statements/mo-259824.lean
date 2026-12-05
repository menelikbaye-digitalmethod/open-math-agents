import Mathlib

/-!
# nilpotent permutation groups

Source: https://mathoverflow.net/questions/259824 (2017).
Credit: @yhay81

The question considers a transitive nilpotent subgroup `G` of the symmetric group `S_n` and
asks what can be said about the cycle types of its elements. Before asking, it states as known
that `G` does not contain any transposition (with the reason that `S_n` is not nilpotent).
That precise claim is stated here: a transitive nilpotent subgroup of `S_n` contains no
transposition. A comment on the source page disputes it (a Sylow `2`-subgroup of `S_4`).

`S_n` is the permutation group of `Fin n`, transitive means that every point is sent to every
point by some element of `G`, and a transposition is a permutation that swaps two distinct
points (`Equiv.Perm.IsSwap`).

Not stated here: the open-ended part of the question (what else can be said about the cycle
types, and how to detect nilpotency from cycle types).
-/

namespace OMA.S_mo_259824

/-- A transitive nilpotent subgroup of `S_n` contains no transposition. -/
theorem main :
    ∀ (n : ℕ) (G : Subgroup (Equiv.Perm (Fin n))),
      (∀ a b : Fin n, ∃ g ∈ G, g a = b) → Group.IsNilpotent G →
        ∀ g ∈ G, ¬ g.IsSwap := by
  sorry

end OMA.S_mo_259824
