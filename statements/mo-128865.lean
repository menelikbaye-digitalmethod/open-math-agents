import Mathlib

/-!
# Amenable groups with cyclic centralizers

Source: https://mathoverflow.net/questions/128865
Credit: @petepp2

Can one characterize the amenable groups in which the centralizer of every non-identity element is
cyclic? For example, must they be solvable?

We state the positive answer to the example question. Amenability of the discrete group `G` is
expressed by Følner's condition: for every finite `S ⊆ G` and `ε > 0` there is a finite nonempty
`F ⊆ G` with `|sF \ F| < ε |F|` for all `s ∈ S`.
-/

namespace OMA.S_mo_128865

/-- Følner's condition (amenability of the discrete group `G`). -/
def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((fun x => s * x) '' (F : Set G)) \ (F : Set G)).ncard < ε * F.card

/-- MathOverflow 128865: an amenable group in which every non-identity element has a cyclic
centralizer is solvable. -/
theorem main : ∀ (G : Type) [Group G], Folner G →
    (∀ x : G, x ≠ 1 → IsCyclic (Subgroup.centralizer {x})) → Group.IsSolvable G := by
  sorry

end OMA.S_mo_128865
