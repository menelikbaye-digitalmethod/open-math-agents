import Mathlib

/-! # Hyperbolic element of a Lie group
https://mathoverflow.net/questions/488566

Use a Witt basis: the first and third basis vectors pair to 1 and the middle one has norm 1. Geometric hyperbolicity means exactly two fixed boundary points (null complex lines).
-/
namespace OMA.S_mo_488566
abbrev V := Fin 3 → ℂ
abbrev M := Matrix (Fin 3) (Fin 3) ℂ
def J : M := !![0,0,1; 0,1,0; 1,0,0]
def boundaryFixed (g : M) (x : V) : Prop := x ≠ 0 ∧ dotProduct (star x) (J.mulVec x) = 0 ∧ ∃ a : ℂ, g.mulVec x = a • x
def hyperbolic (g : M) : Prop := ∃ u v : V, boundaryFixed g u ∧ boundaryFixed g v ∧ (¬ ∃ c : ℂ, u = c • v) ∧ ∀ x, boundaryFixed g x → (∃ c : ℂ, x = c • u) ∨ ∃ c : ℂ, x = c • v
theorem main : ∀ g : M, g ≠ 1 → g.det = 1 → g.conjTranspose * J * g = J → (hyperbolic g ↔ ∀ a : ℂ, (∃ x : V, x ≠ 0 ∧ g.mulVec x = a • x) → ∃ r : ℝ, 0 < r ∧ a = (r : ℂ)) := by sorry
end OMA.S_mo_488566
