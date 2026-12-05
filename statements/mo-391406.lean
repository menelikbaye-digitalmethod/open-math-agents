import Mathlib

/-!
# Inverse of the "codimension matrix" of a polytope
For a polytope P the question builds the matrix A indexed by all faces of P with
A(F1,F2) = t^m if F1 is a subface of F2 of codimension m and 0 otherwise, and observes
that A^{-1} seems to be A with the odd powers of t negated. (The question writes this as
"replace t^n by t^{-n} for odd n"; its own interval example, whose inverse has entries -t,
shows that negating odd powers, i.e. t^n -> (-t)^n, is meant, and that is what is
formalized.)

This file formalizes the question's claim only for the family of simplices: for every
dimension d and every commutative ring R with element t, the faces of the d-simplex are the
nonempty subsets of its d+1 vertices (the empty face is not included, as in the question's
interval example, which is the case d = 1), a face F1 is a subface of F2 iff F1 is a subset
of F2 and the codimension of F1 in F2 is |F2| - |F1|. The statement says that the matrix B
obtained from A by negating the odd powers of t is a two-sided inverse of A. The general
claim for arbitrary abstract polytopes is NOT formalized.

Source: https://mathoverflow.net/questions/391406

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_391406

/-- Faces of the d-simplex: nonempty subsets of its d+1 vertices. -/
abbrev Face (d : ℕ) : Type := {s : Finset (Fin (d + 1)) // s.Nonempty}

/-- The codimension matrix: entry `t ^ m` if `F1` is a subface of `F2` of codimension `m`. -/
def codimMatrix {R : Type} [CommRing R] (t : R) (d : ℕ) : Matrix (Face d) (Face d) R :=
  fun F1 F2 => if F1.1 ⊆ F2.1 then t ^ (F2.1.card - F1.1.card) else 0

/-- The same matrix with the odd powers of `t` negated. -/
def oddNegated {R : Type} [CommRing R] (t : R) (d : ℕ) : Matrix (Face d) (Face d) R :=
  fun F1 F2 =>
    if F1.1 ⊆ F2.1 then
      (if Odd (F2.1.card - F1.1.card) then -(t ^ (F2.1.card - F1.1.card))
        else t ^ (F2.1.card - F1.1.card))
    else 0

theorem main : ∀ (R : Type) [CommRing R] (t : R) (d : ℕ),
    codimMatrix t d * oddNegated t d = 1 ∧ oddNegated t d * codimMatrix t d = 1 := by sorry

end OMA.S_mo_391406
