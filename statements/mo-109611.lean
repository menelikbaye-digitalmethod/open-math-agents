import Mathlib

/-!
# Cyclic Sylow $p$-subgroup in finite simple groups

Source: https://mathoverflow.net/questions/109611
Credit: @stoyanov-x

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_mo_109611

/-- A group has a cyclic Sylow `p`-subgroup. -/
def HasCyclicSylow (G : Type*) [Group G] (p : ℕ) (hp : p.Prime) : Prop :=
  letI : Fact p.Prime := ⟨hp⟩
  ∃ P : Sylow p G, IsCyclic P

/-- Every nontrivial finite simple group has a cyclic Sylow subgroup for some prime. -/
theorem main :
    ∀ (G : Type*) [Group G] [Finite G] [IsSimpleGroup G],
      ∃ p : ℕ, ∃ hp : p.Prime, HasCyclicSylow G p hp := by
  sorry

end OMA.S_mo_109611

