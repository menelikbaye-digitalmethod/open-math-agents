import Mathlib

/-!
# A single conjugacy class containing two elements and their commutator

Source: https://mathoverflow.net/questions/514726
Credit: @strickvl

The question asks for the converse to the elementary solvability obstruction.
This is the proposed implication for all finite groups. The simple-group
case follows from Bandman et al., Corollary 1.3. Wilson's general theorem
uses a product of 56 commutators.
-/

namespace OMA.S_mo_514726

def HasWitness (G : Type*) [Group G] : Prop :=
  ∃ x y : G, x ≠ 1 ∧ y ≠ 1 ∧ IsConj x y ∧ IsConj x (x*y*x⁻¹*y⁻¹)

theorem main : ∀ (G : Type) [Group G] [Finite G], ¬ IsSolvable G → HasWitness G := by
  sorry

end OMA.S_mo_514726
