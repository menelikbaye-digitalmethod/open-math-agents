import Mathlib

/-! # Conjugacy classes in centralizers
https://mathoverflow.net/questions/377978

We test the proposed implication already in the complex reductive group GL₃(ℂ),
realized as the set of units in the matrix algebra with the induced topology.
-/
namespace OMA.S_mo_377978
abbrev M := Matrix (Fin 3) (Fin 3) ℂ

def invertibles : Set M := {x | IsUnit x}
def C (g : M) := connectedComponentIn {x : M | x ∈ invertibles ∧ x*g = g*x} 1
/-- Conjugation by an element of S, written in intertwining form. -/
def orbit (S : Set M) (h : M) : Set M := {k | ∃ x ∈ S, x*h = k*x}

theorem main : ∀ g ∈ invertibles, ∀ h ∈ C g, ∀ k ∈ C g,
  k ∈ orbit invertibles h → k ∈ closure (orbit (C g) h) → k ∈ orbit (C g) h := by sorry
end OMA.S_mo_377978
