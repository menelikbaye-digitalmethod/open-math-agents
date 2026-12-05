import Mathlib

/-!
# Status of the automorphism tower problem for finite groups

Source: https://mathoverflow.net/questions/446759
Credit: @huddster2000

The question quotes Kourovka notebook problem 11.123 (M. Short): for a group `G` define
`A₁(G) = G` and `Aᵢ₊₁(G) = Aut(Aᵢ(G))`. Does there exist a finite group `G` for which this
sequence contains infinitely many non-isomorphic groups? There are no answers (the asker knows
only Wielandt's negative answer when `Z(G) = 1`). This statement records the affirmative claim.

Conventions:
* The sequence is indexed from `0`: `tower G 0 = G` and `tower G (k + 1) = MulAut (tower G k)`,
  each carried with its group structure.
* The sequence contains infinitely many non-isomorphic groups exactly when there is a sequence of
  indices `f 0, f 1, ...` whose iterates are pairwise non-isomorphic.
-/

namespace OMA.S_mo_446759

/-- The sequence `G, Aut(G), Aut(Aut(G)), ...` with its group structures. -/
def tower (G : Type) [Group G] : ℕ → Σ T : Type, Group T
  | 0 => ⟨G, inferInstance⟩
  | k + 1 =>
    letI := (tower G k).2
    ⟨MulAut (tower G k).1, inferInstance⟩

/-- The `i`-th and `j`-th terms of the sequence are isomorphic groups. -/
def TowerIso (G : Type) [Group G] (i j : ℕ) : Prop :=
  letI := (tower G i).2
  letI := (tower G j).2
  Nonempty ((tower G i).1 ≃* (tower G j).1)

theorem main :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (f : ℕ → ℕ),
      ∀ i j : ℕ, i ≠ j → ¬ TowerIso G (f i) (f j) := by
  sorry

end OMA.S_mo_446759
