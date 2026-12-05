import Mathlib

/-!
# The graph topologies for powersets

Source: https://mathoverflow.net/questions/443076
Credit: @harryxo

Emily asks how the graph topology on the powerset of an arbitrary topological
space compares with the Vietoris topology when the two-point target is discrete,
Sierpiński, or indiscrete.

Formalization notes
* A subset of `X` represents its characteristic map to `Bool`. The generators
  test whether the entire graph lies in an open subset of the product. All
  characteristic maps are allowed.
* The question names Vietoris as the comparison topology. The theorem gives
  both inclusions of open sets for each of the three target topologies, using
  Mathlib's Vietoris topology on the full powerset.
* Mathlib's order on topologies is reversed inclusion of their open sets.
-/

namespace OMA.S_mo_443076

/-- The Sierpiński topology with `true` as the open singleton. -/
def sierpinski : TopologicalSpace Bool where
  IsOpen U := false ∈ U → true ∈ U
  isOpen_univ := fun _ => Set.mem_univ _
  isOpen_inter := fun _ _ hU hV h => ⟨hU h.1, hV h.2⟩
  isOpen_sUnion := fun _ hU h => by
    obtain ⟨U, hUs, hf⟩ := Set.mem_sUnion.mp h
    exact Set.mem_sUnion.mpr ⟨U, hUs, hU U hUs hf⟩

/-- Subsets whose characteristic graphs are contained in `W`. -/
def graphOpen {X : Type*} (W : Set (X × Bool)) : Set (Set X) :=
  {A | (∀ x ∈ A, (x, true) ∈ W) ∧ (∀ x ∉ A, (x, false) ∈ W)}

/-- The graph topology on the full powerset, for a chosen topology on `Bool`. -/
def graphTopology (X : Type*) [TopologicalSpace X] (τ : TopologicalSpace Bool) :
    TopologicalSpace (Set X) := by
  letI : TopologicalSpace Bool := τ
  exact TopologicalSpace.generateFrom (graphOpen '' {W : Set (X × Bool) | IsOpen W})

theorem main : ∀ (X : Type*) [TopologicalSpace X],
    (graphTopology X ⊥ ≤ TopologicalSpace.vietoris X ↔ T1Space X) ∧
    (TopologicalSpace.vietoris X ≤ graphTopology X ⊥ ↔ Finite X ∧ DiscreteTopology X) ∧
    (graphTopology X sierpinski ≤ TopologicalSpace.vietoris X ↔ IsEmpty X) ∧
    (TopologicalSpace.vietoris X ≤ graphTopology X sierpinski ↔
      Finite X ∧ DiscreteTopology X) ∧
    (graphTopology X ⊤ ≤ TopologicalSpace.vietoris X ↔ IsEmpty X) ∧
    TopologicalSpace.vietoris X ≤ graphTopology X ⊤ := by
  sorry

end OMA.S_mo_443076
