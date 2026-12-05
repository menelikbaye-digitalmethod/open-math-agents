import Mathlib

/-!
# Continuity of multiplicative character

Let `G` be a discrete group and let `StoneCech G` be its Stone-Cech compactification, equipped with
the canonical right-topological semigroup multiplication extending the group operation on `G`
(where right translations `x ↦ x * y` are continuous for all `y : StoneCech G` and left
translations `y ↦ stoneCechUnit g * y` are continuous for all `g : G`).

Question 1 asks whether there exists a discrete group `G` and a multiplicative character
`γ : StoneCech G → Circle` (a map preserving the semigroup multiplication, not assumed continuous)
that is not continuous.

Formalized here: Question 1. (Question 2 informally asks for a concrete example rather than an
abstract one and is not formalized.)

Source: https://mathoverflow.net/questions/119618
Credit: @Andyi955
-/

namespace OMA.S_mo_119618

/-- Continuous extension of left translation by `g : G` to `StoneCech G`. -/
noncomputable def leftMul {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) : StoneCech G → StoneCech G :=
  stoneCechExtend (continuous_of_discreteTopology : Continuous fun h : G => stoneCechUnit (g * h))

/-- Canonical right-topological semigroup multiplication on `StoneCech G`, extending the group
multiplication on `G` via `stoneCechUnit`. Right translations `x ↦ stoneCechMul x y` are continuous
for every `y : StoneCech G`, and left translations `y ↦ stoneCechMul (stoneCechUnit g) y` are
continuous for every `g : G`. -/
noncomputable def stoneCechMul {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
    (x y : StoneCech G) : StoneCech G :=
  stoneCechExtend (continuous_of_discreteTopology : Continuous fun g : G => leftMul g y) x

/-- A discrete group `G` admits a discontinuous multiplicative character `StoneCech G → Circle`. -/
def HasDiscontinuousStoneCechChar (G : Type) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : Prop :=
  ∃ γ : StoneCech G → Circle,
    (∀ x y : StoneCech G, γ (stoneCechMul x y) = γ x * γ y) ∧ ¬ Continuous γ

/-- Question 1 of MO-119618: There exists a discrete group `G` and a multiplicative character
`γ : StoneCech G → Circle` that is not continuous. -/
theorem main :
    ∃ (G : Type) (hG : Group G) (hT : TopologicalSpace G) (hD : @DiscreteTopology G hT),
      @HasDiscontinuousStoneCechChar G hG hT hD := by
  sorry

end OMA.S_mo_119618
