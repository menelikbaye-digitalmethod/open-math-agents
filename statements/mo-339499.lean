import Mathlib

/-!
# Ring epimorphisms and finiteness assumptions

Source: https://mathoverflow.net/questions/339499
Credit: @Aryan-Poonacha

The question: Let f : A → B be a ring epimorphism. For commutative A and B, if f makes B a
finitely generated A-module then f must be surjective. The first ask, stated here:

  For example, if A and B are finite-dimensional algebras over a field K and f is K-linear, does
  it hold?

that is: must f be surjective? Answer stated: no. The statement is the negation of the claim as
asked.

How the question is encoded:
- A K-linear ring map between K-algebras is a K-algebra homomorphism `f : A →ₐ[K] B`.
- f is a ring epimorphism: for every ring C and ring homomorphisms g, h : B → C, if g ∘ f = h ∘ f
  then g = h.
- Finite-dimensional is `FiniteDimensional K A` and `FiniteDimensional K B`.

Left out: the second ask, More generally, if B is of finite length over A (both right and left,
let us say), does it hold?

The question had no answer, no accepted answer and no comments when read (2026-11-29 UTC). The
answer and the proof given for this statement are this submission's own, not taken from the source.
-/

namespace OMA.S_mo_339499

theorem main : ¬ (∀ (K : Type) [Field K] (A B : Type) [Ring A] [Ring B] [Algebra K A] [Algebra K B]
    [FiniteDimensional K A] [FiniteDimensional K B] (f : A →ₐ[K] B),
    (∀ (C : Type) [Ring C] (g h : B →+* C),
      g.comp (f : A →+* B) = h.comp (f : A →+* B) → g = h) →
    Function.Surjective f) := by
  sorry

end OMA.S_mo_339499
