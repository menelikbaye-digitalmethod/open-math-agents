import Mathlib

/-!
# What is the grading of x(x−1)R[x]? Loopspace for Karoubi-Villamayor K-theory.
Source: https://mathoverflow.net/questions/97210
Credit: @Aryan-Poonacha
Can't we just apply the exercise to $\Omega R$ as well?
No, the vanishing argument does not apply in general. I read the question
and displayed comments on 2026-11-29 UTC. There was no accepted answer.
Wilberd van der Kallen and Steven Landsburg (2012-05-17) discussed the
missing grading and the failure of the proposed degree rule. The argument
that even an alternative positive grading need not exist is this submission's
own. The follow-up about the polynomial degree rule is covered by the
source comments.

Applying the exercise as for xR[x] requires a nonnegative grading with zero degree-zero part.
A possibly nonunital coefficient ring is represented inside a unital ring, as in its unitalization.
-/
namespace OMA.S_mo_97210

universe u

def loopSet {B : Type u} [Ring B] (R : NonUnitalSubring B) : Set (Polynomial B) :=
  {p | ∃ q : Polynomial B, (∀ k : ℕ, q.coeff k ∈ R) ∧
    p = (Polynomial.X ^ 2 - Polynomial.X) * q}

theorem main :
    ¬ (∀ (B : Type u) [Ring B] (R : NonUnitalSubring B),
      ∃ G : ℕ → AddSubgroup (Polynomial B),
        G 0 = ⊥ ∧
        (∀ (i : ℕ) (p : Polynomial B), p ∈ G i → p ∈ loopSet R) ∧
        (∀ p ∈ loopSet R, ∃! h : Polynomial (Polynomial B),
          h.eval 1 = p ∧ ∀ i : ℕ, h.coeff i ∈ G i) ∧
        (∀ (i j : ℕ) (p q : Polynomial B),
          p ∈ G i → q ∈ G j → p * q ∈ G (i + j))) := by
  sorry

end OMA.S_mo_97210
