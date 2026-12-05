import Mathlib
/-! # Central extensions of automorphisms of Bruhat-Tits trees
https://mathoverflow.net/questions/41843

Edge-rooted coordinates for the (q+1)-regular Bruhat-Tits tree: the two empty words
are joined, and each word on either side has q children. -/
namespace OMA.S_mo_41843
abbrev V (q : ℕ) := ZMod 2 × List (Fin q)
def link {q : ℕ} (x y : V q) : Prop :=
 (x.2 = [] ∧ y.2 = [] ∧ x.1 ≠ y.1) ∨ (x.1 = y.1 ∧ ∃ i, y.2 = i :: x.2)
def tree (q : ℕ) := SimpleGraph.fromRel (@link q)
abbrev Aut (q : ℕ) := tree q ≃g tree q
theorem main : ∀ q : ℕ, 2 ≤ q → ∃ (E : Type) (_ : Group E) (p : E →* Aut q),
 Function.Surjective p ∧ p.ker ≤ Subgroup.center E ∧ ¬ ∃ s : Aut q →* E, ∀ g, p (s g) = g := by sorry
end OMA.S_mo_41843
