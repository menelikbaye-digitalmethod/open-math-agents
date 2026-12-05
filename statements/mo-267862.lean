import Mathlib

/-!
# The proposed intersection of unipotent radicals need not be normal

D_S, [MathOverflow 267862](https://mathoverflow.net/questions/267862), asks
whether `N_{wθ} ∩ w N_θ w⁻¹` is normal in `N_{wθ}` whenever `wθ ⊆ Δ`.
Here is a counterexample within the stated hypotheses: take the split connected
reductive group GL₃ over the field with two elements and take θ empty. The
standard parabolic is the upper triangular Borel, and its unipotent radical
consists exactly of the matrices upper unitriangular in the standard basis.
Every permutation of the basis represents an allowed Weyl element (it sends
the empty set to itself); its conjugate radical consists of matrices upper
unitriangular in that permuted order. We disprove closure of their intersection
under conjugation by the standard radical on rational points, which already
rules out the proposed normality of algebraic groups. `Z` is a two-sided
inverse of `Y`. No classification under extra restrictions on `w` is asserted.
Background: elementary transvections and their commutator relations, as in
Weisstein, *Elementary Matrix*, MathWorld, and the Steinberg presentation.
Formalization: AndrewG179.
-/
namespace OMA.S_mo_267862
abbrev M := Matrix (Fin 3) (Fin 3) (ZMod 2)

def Upper (A : M) : Prop := (∀ i, A i i = 1) ∧ ∀ i j, j < i → A i j = 0

def InBoth (w : Equiv.Perm (Fin 3)) (A : M) : Prop :=
  Upper A ∧ Upper (fun i j => A (w i) (w j))

theorem main : ∃ (w : Equiv.Perm (Fin 3)) (X Y Z : M),
    InBoth w X ∧ Upper Y ∧ Y * Z = 1 ∧ Z * Y = 1 ∧ ¬ InBoth w (Y * X * Z) := by sorry

end OMA.S_mo_267862
