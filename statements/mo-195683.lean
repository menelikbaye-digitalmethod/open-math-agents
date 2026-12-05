import Mathlib

/-!
# A just-infinite group with a proper finite-index subgroup isomorphic to itself

Source: https://mathoverflow.net/questions/195683
Credit: @petepp2

Many finitely generated groups `G` have a proper subgroup of finite index isomorphic to `G`:
virtually nilpotent groups, lamplighter groups, Baumslag–Solitar groups.

Is there a just-infinite group `G` (infinite, every nontrivial normal subgroup has finite index)
with a proper subgroup of finite index isomorphic to `G`, which is not virtually nilpotent?

We consider finitely generated groups, as in the source, and state the positive answer.
-/

namespace OMA.S_mo_195683

/-- `G` is just-infinite. -/
def JustInfinite (G : Type) [Group G] : Prop :=
  Infinite G ∧ ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N.FiniteIndex

/-- `G` has a nilpotent subgroup of finite index. -/
def VirtNilpotent (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H

/-- MathOverflow 195683: a finitely generated just-infinite group, not virtually nilpotent, with a
proper finite-index subgroup isomorphic to the whole group. -/
theorem main : ∃ (G : Type) (_ : Group G), Group.FG G ∧ JustInfinite G ∧ ¬ VirtNilpotent G ∧
    ∃ H : Subgroup G, H.FiniteIndex ∧ H ≠ ⊤ ∧ Nonempty (H ≃* G) := by
  sorry

end OMA.S_mo_195683
