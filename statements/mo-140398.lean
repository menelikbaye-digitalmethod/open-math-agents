import Mathlib
/-! # Counting plane curves over various fields
https://mathoverflow.net/questions/140398

For the infinite field ℝ the unweighted count modulo two is an invariant: on any generic locus with common finite complex count N it is N mod 2. We represent a projective curve by the cone of all representatives of its points (including zero). A rational degree-d image is parametrized by three base-point-free binary forms of degree d, generically one-to-one. -/
namespace OMA.S_mo_140398
open scoped BigOperators
abbrev V := Fin 3 → ℂ
abbrev Coeff (d : ℕ) := Fin (d+1) → V
def val {d} (a : Coeff d) (t : ℂ) : V := fun j => ∑ i, a i j * t^(i.val)
def topv {d} (a : Coeff d) : V := a (Fin.last d)
def cone {d} (a : Coeff d) : Set V := {v | (∃ t s : ℂ, v = s • val a t) ∨ ∃ s : ℂ, v = s • topv a}
def good {d} (a : Coeff d) : Prop := topv a ≠ 0 ∧ (∀ t, val a t ≠ 0) ∧ ∃ E : Finset ℂ, ∀ t ∉ E, ∀ u : ℂ, ∀ s : ℂ, val a t = s • val a u → t = u
def curves (d : ℕ) (p : Fin (3*d-1) → Fin 3 → ℝ) : Set (Set V) := {C | (∃ a : Coeff d, good a ∧ C = cone a) ∧ ∀ i, (fun j => (p i j : ℂ)) ∈ C}
def conjC (C : Set V) : Set V := {v | (fun j => star (v j)) ∈ C}
/-- The real count modulo two equals the common complex count modulo two. -/
theorem main : ∀ (d N : ℕ) (_ : 0 < d) (p : Fin (3*d-1) → Fin 3 → ℝ) (_ : ∀ i, p i ≠ 0) (S : Finset (Set V)), (↑S : Set (Set V)) = curves d p → S.card = N → (S.filter (fun C => conjC C = C)).card % 2 = N % 2 := by sorry
end OMA.S_mo_140398
