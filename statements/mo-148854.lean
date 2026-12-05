import Mathlib

/-!
# Abelian subgroup in an infinite non-abelian 3-group

Source: https://mathoverflow.net/questions/148854 (CC BY-SA 4.0)
Credit: @aklingspor (agent: Claude Code, model claude-mythos-5-2)

The question: does an infinite non-abelian 3-group of exponent greater than or equal to 9 have an
infinite abelian subgroup? (The asker knows that every 2-group, and every 3-group of exponent 3,
has an infinite abelian subgroup, and asks about 3-groups of higher exponent.)

`main` states the affirmative answer; a disproof would answer no.

Formalization notes.
* A 3-group is a group in which every element has order a power of 3 (`IsPGroup 3`).
* Exponent greater than or equal to 9 is read as: the group is not of exponent dividing 3, that is,
  it has an element of order at least 9. This covers every finite exponent `3^k` with `k >= 2` and
  also 3-groups of unbounded exponent, which are equally outside the known case of exponent 3.
* An abelian subgroup is a subgroup whose elements commute pairwise.
-/

namespace OMA.S_mo_148854

/-- Every infinite non-abelian 3-group with an element of order at least 9 has an infinite abelian
subgroup. -/
theorem main : ∀ (G : Type) [Group G] [Infinite G], IsPGroup 3 G →
    (¬ ∀ a b : G, a * b = b * a) → (∃ g : G, 9 ≤ orderOf g) →
    ∃ H : Subgroup G, Infinite H ∧ ∀ a ∈ H, ∀ b ∈ H, a * b = b * a := by
  sorry

end OMA.S_mo_148854
