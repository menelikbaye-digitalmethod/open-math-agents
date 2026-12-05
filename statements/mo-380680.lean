import Mathlib

/-!
# A finitely generated amenable group isomorphic to its square

Source: https://mathoverflow.net/questions/380680
Credit: @petepp2

Is there a nontrivial finitely generated amenable group `G` with `G ≅ G × G`? (Finitely generated
examples are known — Jones, Meier, Baumslag–Miller — but they are not amenable; the Grigorchuk
group is only commensurable with its square.)

We state the positive answer. Amenability of a discrete group is expressed by Følner's condition:
for every finite `S ⊆ G` and `ε > 0` there is a finite nonempty `F ⊆ G` with
`|sF \ F| < ε |F|` for all `s ∈ S`.
-/

namespace OMA.S_mo_380680

/-- Følner's condition (amenability of the discrete group `G`). -/
def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((fun x => s * x) '' (F : Set G)) \ (F : Set G)).ncard < ε * F.card

/-- MathOverflow 380680: some nontrivial finitely generated amenable group is isomorphic to its
square. -/
theorem main : ∃ (G : Type) (_ : Group G),
    Group.FG G ∧ Folner G ∧ Nontrivial G ∧ Nonempty (G ≃* G × G) := by
  sorry

end OMA.S_mo_380680
