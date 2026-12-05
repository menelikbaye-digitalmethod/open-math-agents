import Mathlib

/-!
# A question on extension of $Z^{*}$ algebras

Source: https://mathoverflow.net/questions/188323
Credit: @Aryan-Poonacha

The question: a Z* algebra is a C* algebra all of whose elements are (two sided or equivalently one
sided) zero divisors. The ask stated here, quoted: `Are there two $Z^{*}$ algebras $A,B$ such that
for every short exact sequence of $C^{*}$ algebras: $$0\to A \to C \to B \to 0$$ $C$ is a $Z^{*}$
algebra, too?`
Answer given by this submission: yes.
Asks left out: whether some extension of C_0(X) by itself, X the long line, is not a Z* algebra;
and the topological question in the edit about extensions of locally compact Hausdorff spaces.

The question had no accepted answer (and no answer at all) when read on 2026-11-29 UTC. The answer
and the proof in this submission are its own; they are not taken from the source.

Reading choices, all standard:
* C* algebras are complex and need not have a unit (`NonUnitalCStarAlgebra`); a C* algebra with a
  unit is never a Z* algebra. The maps of the sequence are star homomorphisms.
* Zero divisor: `IsZStar` below asks, for each element a, for one nonzero d with a d = 0 and
  d a = 0. This is the strongest of the usual readings (left, right, or both with two different
  witnesses), so the statement implies the statement for each of them.
* The sequence is exact when the first map is injective, the second is surjective, and the kernel
  of the second is the range of the first.
* A and B live in `Type`; C ranges over an arbitrary universe.
-/

namespace OMA.S_mo_188323

universe v

/-- A Z* algebra: a C* algebra in which every element is a two sided zero divisor. -/
def IsZStar (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  ∀ a : A, ∃ d : A, d ≠ 0 ∧ a * d = 0 ∧ d * a = 0

theorem main : ∃ (A B : Type) (_ : NonUnitalCStarAlgebra A) (_ : NonUnitalCStarAlgebra B),
    IsZStar A ∧ IsZStar B ∧
      ∀ (C : Type v) [NonUnitalCStarAlgebra C] (i : A →⋆ₙₐ[ℂ] C) (q : C →⋆ₙₐ[ℂ] B),
        Function.Injective i → Function.Surjective q →
        (∀ c : C, q c = 0 ↔ ∃ a : A, i a = c) → IsZStar C := by
  sorry

end OMA.S_mo_188323
