import Mathlib
/-! # Relation between different versions of Bar-Natan homology
https://mathoverflow.net/questions/309702

Use the cube for the closure of the positive two-strand braid with three crossings
(the trefoil), ignoring quantum grading. In heights 1,2,3 a resolution has 1,2,3
circles respectively. The three top circles are the three cyclic gaps between
crossings. Index a height-two state by its unsplit gap i (the isolated top
circle); its other circle splits into the remaining two top circles. All the
edges in these two differentials are splits. Circle labels false,true mean 1,x.
-/
namespace OMA.S_mo_309702
abbrev F := ZMod 2
abbrev R := Polynomial F
abbrev C1 (A : Type) := Fin 3 → Bool → A
abbrev C2 (A : Type) := Fin 3 → Bool → Bool → A
/-- Coefficient of an ordered output of the BN coproduct Δ(1)=1x+x1+u11, Δ(x)=xx. -/
def split {A : Type} [CommRing A] (u : A) (v : Bool → A) : Bool → Bool → A
| false,false => u * v false
| true,true => v true
| _,_ => v false
/-- Label height-one states by the single crossing, numbered so i is the crossing
absent in height-two state i. Both incoming splits have the same symmetric coproduct. -/
def d1 {A : Type} [CommRing A] (u : A) (v : C1 A) : C2 A := fun i a b => split u (v (i+1)) a b + split u (v (i+2)) a b
/-- First input label of a height-two component is on the isolated circle. -/
def d2 {A : Type} [CommRing A] (u : A) (v : C2 A) (s : Fin 3 → Bool) : A := ∑ i, split u (v i (s i)) (s (i+1)) (s (i+2))
/-- Necessary surjectivity of setting U=0 on homology: every height-two cycle
at U=0 is the specialization of a polynomial cycle up to a boundary. -/
theorem main : ∀ z : C2 F, (∀ s, d2 0 z s = 0) → ∃ p : C2 R, (∀ s, d2 Polynomial.X p s = 0) ∧ ∃ b : C1 F, ∀ i a c, z i a c = (p i a c).eval 0 + d1 0 b i a c := by sorry
end OMA.S_mo_309702
