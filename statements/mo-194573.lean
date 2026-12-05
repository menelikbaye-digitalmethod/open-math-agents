import Mathlib

/-!
# Elements of order 3 normalizing no non-identity 2-subgroups in almost simple groups

Source: https://mathoverflow.net/questions/194573
Credit: @huddster2000

A finite group `G` is almost simple if it has a unique minimal normal subgroup, and that
subgroup is a non-abelian simple group. The question asks whether such an almost simple
group `G` can contain an element `x` of order `3` which normalizes no non-identity
`2`-subgroup of `G`.

A non-trivial normal subgroup `S` contained in every non-trivial normal subgroup is
exactly the unique minimal normal subgroup of `G`.
-/

namespace OMA.S_mo_194573

/-- `G` has a unique minimal normal subgroup, and it is a non-abelian simple group. -/
def IsAlmostSimple (G : Type) [Group G] : Prop :=
  ∃ S : Subgroup G, S.Normal ∧ S ≠ ⊥ ∧
    (∀ N : Subgroup G, N.Normal → N ≠ ⊥ → S ≤ N) ∧
    IsSimpleGroup S ∧ ¬ ∀ a b : S, a * b = b * a

theorem main : ∃ (G : Type) (_ : Group G) (_ : Finite G), IsAlmostSimple G ∧
    ∃ x : G, orderOf x = 3 ∧
      ∀ P : Subgroup G, IsPGroup 2 P → P ≠ ⊥ → x ∉ Subgroup.normalizer (P : Set G) := by
  sorry

end OMA.S_mo_194573
