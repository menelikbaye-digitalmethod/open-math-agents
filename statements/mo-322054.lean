import Mathlib

/-!
# Is the set of points in the irreducible decompositions of this C$^{*}$ -algebra's representations closed?

Source: https://mathoverflow.net/questions/322054
Credit: @Aryan-Poonacha

The question: X and Y are compact Hausdorff spaces and φ : C(X) → M_n(C(Y)) is any
*-homomorphism. For each y in Y take a unitary u_y in M_n(ℂ) and a set of points
X_y = {x^y_1, ..., x^y_n} in X such that for all f in C(X)

  φ(f)(y) = u_y diag(f(x^y_1), ..., f(x^y_n)) u_y^*.

The ask, quoted:

  Is the set $\widetilde{X}:=\bigcup_{y\in Y}X_{y}$ closed in $X$?

Answer stated here: yes; the statement below is the claim as asked. This is the only ask of the
question; nothing is left out.

Conventions. C(X) is the algebra of continuous complex functions `C(X, ℂ)`, and M_n(C(Y)) is
`Matrix (Fin n) (Fin n) C(Y, ℂ)`. A *-homomorphism is a linear multiplicative map that
preserves the star; it is not assumed to preserve the unit (`→⋆ₙₐ[ℂ]`). The value φ(f)(y) is the
complex matrix with entries (φ f i j) y. The unitaries u_y and the points x^y_i are given data,
one choice for every y, exactly as in the question: `u y` and `pts y i`. The set X_y is the
range of `pts y`.

The question had no accepted answer when read (2026-11-29 UTC): it has no answers at all. The
answer and the proof here are this submission's own, not taken from the source.
-/

universe u v

namespace OMA.S_mo_322054

theorem main : ∀ (X : Type u) (Y : Type v) [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (n : ℕ)
    (φ : C(X, ℂ) →⋆ₙₐ[ℂ] Matrix (Fin n) (Fin n) C(Y, ℂ))
    (u : Y → Matrix.unitaryGroup (Fin n) ℂ) (pts : Y → Fin n → X),
    (∀ (y : Y) (f : C(X, ℂ)),
      Matrix.of (fun i j => φ f i j y) =
        (u y : Matrix (Fin n) (Fin n) ℂ) * Matrix.diagonal (fun i => f (pts y i)) *
          star (u y : Matrix (Fin n) (Fin n) ℂ)) →
    IsClosed (⋃ y, Set.range (pts y)) := by
  sorry

end OMA.S_mo_322054
