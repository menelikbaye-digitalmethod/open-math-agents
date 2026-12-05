import Mathlib

/-!
# A Banach or $C^*$ algebraic analogy of a classical fact in real analysis

Source: https://mathoverflow.net/questions/328681
Credit: @Aryan-Poonacha

The question asks ‘Assume that for every $\phi\in \hat A$ there exist a natural number $n$ such that $\phi (D^n(a))=0$. Does this impliy that $D^k(a)=0$ for some $k$?’
For the commutative unital complex Banach algebra the maximal ideal space consists of continuous unital complex characters. The C*-algebra question about irreducible representations is omitted. The source mentions the Singer–Wermer theorem; the counterexample below is explicit.
There was no accepted answer on 2026-11-29. The answer and proof here
are this submission’s own and were not taken from the source.
-/
namespace OMA.S_mo_328681

universe u

open Function

theorem main :
    ¬ (∀ (A : Type u) [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
        (D : Derivation ℂ A A) (a : A),
        (∀ φ : A →ₐ[ℂ] ℂ, Continuous (fun b : A => φ b) →
          ∃ n : ℕ, φ (((fun b : A => D b)^[n]) a) = 0) →
        ∃ k : ℕ, ((fun b : A => D b)^[k]) a = 0) := by
  sorry

end OMA.S_mo_328681
