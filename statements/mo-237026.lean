import Mathlib

/-!
# A finitely presented amenable LERF group that is not virtually solvable

Source: https://mathoverflow.net/questions/237026
Credit: @petepp2

Is there a group with all of these properties?
- finitely presented;
- amenable;
- not virtually solvable;
- LERF: every finitely generated subgroup is closed in the profinite topology, i.e. is an
  intersection of finite-index subgroups.

A finitely presented group is countable, so amenability is equivalent to the Følner condition,
which is the form we use. LERF is stated by separating each element outside a finitely generated
subgroup by a finite-index subgroup. We state the positive answer.
-/

namespace OMA.S_mo_237026

open Classical in
/-- Følner condition (equivalent to amenability for countable groups). -/
noncomputable def Folner (G : Type) [Group G] : Prop :=
  ∀ (S : Finset G) (ε : ℝ), 0 < ε → ∃ F : Finset G, F.Nonempty ∧
    ∀ s ∈ S, (((F.image (s * ·)) \ F).card : ℝ) ≤ ε * F.card

/-- `G` is LERF (locally extended residually finite). -/
def IsLERF (G : Type) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → ∀ g : G, g ∉ H →
    ∃ K : Subgroup G, K.FiniteIndex ∧ H ≤ K ∧ g ∉ K

/-- `G` has a solvable subgroup of finite index. -/
def VirtSolvable (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H

/-- MathOverflow 237026: there is a finitely presented amenable LERF group that is not virtually
solvable. -/
theorem main : ∃ (G : Type) (_ : Group G),
    Group.IsFinitelyPresented G ∧ Folner G ∧ ¬ VirtSolvable G ∧ IsLERF G := by
  sorry

end OMA.S_mo_237026
