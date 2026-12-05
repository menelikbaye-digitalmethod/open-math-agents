import Mathlib
/-! # Hyperplane sections of principal homogeneous spaces
https://mathoverflow.net/questions/207790

Use the Grassmannian models of C₂/P₂ (Lagrangian planes) and A₃/P₂
(all planes). The six coordinates are ordered 01,02,03,12,13,23.
Points in Plücker projective space are represented by their nonzero lifts.
-/
namespace OMA.S_mo_207790
abbrev V := Fin 4 → ℂ
abbrev W := Fin 6 → ℂ
def minor (x y : V) (i j : Fin 4) := x i * y j - x j * y i
def pl (x y : V) : W := ![minor x y 0 1, minor x y 0 2, minor x y 0 3, minor x y 1 2, minor x y 1 3, minor x y 2 3]
def form (x y : V) := x 0 * y 1 - x 1 * y 0 + x 2 * y 3 - x 3 * y 2
def grass : Set W := {p | p ≠ 0 ∧ ∃ x y, pl x y = p}
def lagr : Set W := {p | p ≠ 0 ∧ ∃ x y, pl x y = p ∧ ∀ a b c d : ℂ, form (a • x + b • y) (c • x + d • y) = 0}
theorem main : (∀ x, (∀ y, form x y = 0) → x = 0) ∧
    ∃ l : W →ₗ[ℂ] ℂ, l ≠ 0 ∧ lagr = grass ∩ {p | l p = 0} := by sorry
end OMA.S_mo_207790
