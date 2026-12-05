import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Does Levi operator always map one-word varieties to one-word varieties?

Source: https://mathoverflow.net/questions/343811 (2019).
Credit: @yhay81

For a group variety `𝔘`, the question defines `L(𝔘)` as the class of groups `G` such that the
normal closure `⟨⟨g⟩⟩` of every element `g ∈ G` lies in `𝔘`. In passing it states that
`𝔘 ⊆ L(𝔘)` can be strict: the Levi operator maps the variety of abelian groups to the variety
of `2`-Engel groups.

That side claim is stated here, in two parts:

* for every group `G`, every normal closure `⟨⟨g⟩⟩` is abelian if and only if `G` satisfies the
  `2`-Engel law `[[x, y], y] = 1`, with the commutator `⁅x, y⁆ = x * y * x⁻¹ * y⁻¹`;
* the inclusion of the abelian groups in `L(abelian)` is strict: some `2`-Engel group is not
  abelian.

Not stated here: the actual question (whether `L(𝔘)` is defined by one word whenever `𝔘` is),
which the thread leaves open.
-/

namespace OMA.S_mo_343811

open scoped commutatorElement

/-- The Levi operator sends the abelian groups to the `2`-Engel groups, and this class is larger
than the abelian groups. -/
theorem main :
    (∀ (G : Type) [Group G],
      (∀ g : G, ∀ a ∈ Subgroup.normalClosure ({g} : Set G),
          ∀ b ∈ Subgroup.normalClosure ({g} : Set G), a * b = b * a) ↔
        ∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) ∧
    ∃ (G : Type) (_ : Group G), (∀ x y : G, ⁅⁅x, y⁆, y⁆ = 1) ∧ ∃ x y : G, x * y ≠ y * x := by
  sorry

end OMA.S_mo_343811
