import Mathlib

/-!
# conditions for a subfield of a rational function field to be algebraically closed

Source: https://mathoverflow.net/questions/219054
Credit: @Aryan-Poonacha

The question: Let K = k(x_1, ..., x_n) be a rational function field and L a subfield of K. It first
asks, in general, for a condition that guarantees that L is algebraically closed in K (if α ∈ K is
algebraic over L, then α ∈ L). It then restricts to: k = ℂ; L is the image of an embedding
i : k(y_1, ..., y_m) → K; and each i(y_k) is a multilinear polynomial f_k in x_1, ..., x_n (a
polynomial that is linear in each variable). And asks:

  My real question: For such k, L and K, is it true that L is algebraically closed in K?

Answer stated: no. The statement is the negation of the claim for all n, m and i as asked.

How the question is encoded:
- k(x_1, ..., x_n) is `FractionRing (MvPolynomial (Fin n) ℂ)`.
- An embedding over ℂ is a ℂ-algebra homomorphism `i` between these fields (injective, since the
  source is a field); L is `i.fieldRange`.
- `IsMultilinear f`: the degree of `f` in each variable is at most one.
- L is algebraically closed in K: every `α` in K that is algebraic over L lies in L.

Left out: the opening general question (a condition that guarantees algebraic closedness) and the
follow-up (if not true, what conditions make it true), which are open-ended.

The question had no answer and no accepted answer when read (2026-11-29 UTC); its comments do not
settle it. The answer and the proof given for this statement are this submission's own, not taken
from the source.
-/

namespace OMA.S_mo_219054

/-- A polynomial is multilinear when its degree in each variable is at most one. -/
def IsMultilinear {n : ℕ} (f : MvPolynomial (Fin n) ℂ) : Prop :=
  ∀ j : Fin n, MvPolynomial.degreeOf j f ≤ 1

theorem main : ¬ ∀ (n m : ℕ)
    (i : FractionRing (MvPolynomial (Fin m) ℂ) →ₐ[ℂ] FractionRing (MvPolynomial (Fin n) ℂ)),
    (∀ k : Fin m, ∃ f : MvPolynomial (Fin n) ℂ, IsMultilinear f ∧
      i (algebraMap (MvPolynomial (Fin m) ℂ) (FractionRing (MvPolynomial (Fin m) ℂ))
        (MvPolynomial.X k)) =
        algebraMap (MvPolynomial (Fin n) ℂ) (FractionRing (MvPolynomial (Fin n) ℂ)) f) →
    ∀ α : FractionRing (MvPolynomial (Fin n) ℂ),
      IsAlgebraic i.fieldRange α → α ∈ i.fieldRange := by
  sorry

end OMA.S_mo_219054
