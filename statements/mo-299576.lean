import Mathlib

/-!
Source: https://mathoverflow.net/questions/299576

This formalizes the conjecture stated in the Edit of the question: for a Tychonoff space `Y`
whose connected components are all compact, the quasicomponents of `βY` correspond to the
ultrafilters of the Boolean algebra of clopen subsets of `Y`. The quasicomponent of a point is,
as in the question, the intersection of all clopen sets containing it. The correspondence is the
natural one: a point `p` of `βY` is sent to the family of clopen sets `B ⊆ Y` whose closure in
`βY` contains `p`; the statement says this family is an ultrafilter of clopen sets, every such
ultrafilter arises, and two points have the same family exactly when they lie in the same
quasicomponent. The main question of the post (the components of the Stone-Čech remainder,
and general versions of the cited lemma and theorem) is not covered by this statement.
-/

open Set

universe u

namespace OMA.S_mo_299576

/-- The quasicomponent of a point: the intersection of all clopen sets containing it. -/
def quasiComponent {X : Type*} [TopologicalSpace X] (x : X) : Set X :=
  ⋂₀ {A : Set X | IsClopen A ∧ x ∈ A}

/-- A family `F` of subsets of `Y` is an ultrafilter of the Boolean algebra of clopen subsets
of `Y`: it consists of clopen sets, contains `Y`, omits `∅`, is closed under finite
intersections and under clopen supersets, and contains each clopen set or its complement. -/
def IsClopenUltrafilter {Y : Type*} [TopologicalSpace Y] (F : Set (Set Y)) : Prop :=
  (∀ B ∈ F, IsClopen B) ∧ univ ∈ F ∧ ∅ ∉ F ∧
  (∀ B ∈ F, ∀ C ∈ F, B ∩ C ∈ F) ∧
  (∀ B ∈ F, ∀ C, IsClopen C → B ⊆ C → C ∈ F) ∧
  (∀ B, IsClopen B → B ∈ F ∨ Bᶜ ∈ F)

/-- The clopen subsets of `Y` whose closure in `βY` contains the point `p`. -/
def clopenTrace {Y : Type*} [TopologicalSpace Y] (p : StoneCech Y) : Set (Set Y) :=
  {B | IsClopen B ∧ p ∈ closure (stoneCechUnit '' B)}

theorem main : ∀ (Y : Type u) [TopologicalSpace Y] [T35Space Y],
    (∀ y : Y, IsCompact (connectedComponent y)) →
    (∀ p : StoneCech Y, IsClopenUltrafilter (clopenTrace p)) ∧
    (∀ F : Set (Set Y), IsClopenUltrafilter F → ∃ p : StoneCech Y, clopenTrace p = F) ∧
    (∀ p q : StoneCech Y, clopenTrace p = clopenTrace q ↔ q ∈ quasiComponent p) := by sorry

end OMA.S_mo_299576
