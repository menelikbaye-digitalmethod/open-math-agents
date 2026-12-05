import Mathlib

/-! # Product decomposition for intersection of a parabolic with a mirabolic of a closed subgroup
https://mathoverflow.net/questions/433742

Take G=H=GL₂, Q_G upper triangular, and Q_H the stabilizer of the line through v=(1,1). In the unimodular basis (v,e₂) this is the standard Borel. `mir true` fixes v (Levi kernel of the first diagonal character); `mir false` is the full Borel, covering the literal wording M_H=Q_H. The opposite flag basepoint is the line e₂. The orbit computation below is in homogeneous coordinates: the translates of e₂ are precisely the columns (x,y) with y-x invertible, representing the principal open complement of the line v. This computation works over every base ring, in particular over ℤ_p. In characteristic zero the stabilizer fails to split even using the unipotent radical of the opposite parabolic (as well as using the original one). The last clause gives a sufficient Levi-projection stability criterion for subgroups. -/
namespace OMA.S_mo_433742
open Matrix
abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R
def mir {R : Type*} [CommRing R] (fix : Bool) (g : Mat R) := IsUnit g.det ∧ g 0 0 + g 0 1 = g 1 0 + g 1 1 ∧ (fix = true → g 0 0 + g 0 1 = 1)
def diagM {R : Type*} [CommRing R] (g : Mat R) := g 0 1 = 0 ∧ g 1 0 = 0
def uni {R : Type*} [CommRing R] (g : Mat R) := g 0 0 = 1 ∧ g 1 1 = 1 ∧ (g 0 1 = 0 ∨ g 1 0 = 0)
theorem main : ∀ (R : Type) [CommRing R],
 (∀ fix, ∀ x y : R, (∃ g : Mat R, mir fix g ∧ g 0 1 = x ∧ g 1 1 = y) ↔ IsUnit (y-x)) ∧
 (∀ [CharZero R], ∀ fix, ∃ g : Mat R, mir fix g ∧ g 0 1 = 0 ∧ ¬ ∃ l n : Mat R, mir fix l ∧ diagM l ∧ mir fix n ∧ uni n ∧ g = l*n) ∧
 (∀ (S L N : Subgroup (GL (Fin 2) R)), (∀ g ∈ S, ∀ l ∈ L, ∀ n ∈ N, g = l*n → l ∈ S) → ∀ g ∈ S, (∃ l ∈ L, ∃ n ∈ N, g = l*n) → ∃ l ∈ S ⊓ L, ∃ n ∈ S ⊓ N, g = l*n) := by sorry
end OMA.S_mo_433742
