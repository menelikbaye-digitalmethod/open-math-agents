import Mathlib

namespace OMA.S_mo_492418

/-- In a finite reductive group in defining characteristic `p`, the Borels
of the standard BN-pair are the normalizers of the Sylow `p`-subgroups.
A subgroup is parabolic if it contains a Borel. -/
def IsParabolic {G : Type*} [Group G] (p : ℕ) (H : Subgroup G) : Prop :=
  ∃ S : Sylow p G, Subgroup.normalizer (S.toSubgroup : Set G) ≤ H

/-- Clarification in the proof of Theorem 4.5 in Srinivasan's Representations of Finite Chevalley Groups.
Source: https://mathoverflow.net/questions/492418

Question 1, in the finite fixed-point groups. `S` is the unipotent
Sylow subgroup of the common Borel, and `P₁` and `P₂` contain its
normalizer. `L₁` is the Levi factor of `P₁`, with retraction `π` whose
kernel (the unipotent radical) lies in `S`. We show that the intersection
of the common Borel with `L₁` is a Borel of `L₁` and that `L₁ ∩ P₂`
is parabolic in `L₁`. -/
theorem main : ∀ {G : Type*} [Group G] [Finite G] (p : ℕ) [Fact p.Prime]
    (S : Sylow p G) (P₁ P₂ L₁ : Subgroup G)
    (h₁ : Subgroup.normalizer (S.toSubgroup : Set G) ≤ P₁)
    (h₂ : Subgroup.normalizer (S.toSubgroup : Set G) ≤ P₂)
    (hL : L₁ ≤ P₁) (π : P₁ →* L₁),
    (∀ l : L₁, π (Subgroup.inclusion hL l) = l) →
    π.ker ≤ S.toSubgroup.subgroupOf P₁ →
    (∃ T : Sylow p L₁, Subgroup.normalizer (T.toSubgroup : Set L₁) =
      (Subgroup.normalizer (S.toSubgroup : Set G)).subgroupOf L₁) ∧
    IsParabolic p (P₂.subgroupOf L₁) := by
  sorry

end OMA.S_mo_492418
