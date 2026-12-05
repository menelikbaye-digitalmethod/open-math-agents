import Mathlib

/-!
# Involution in simple algebras

Source: https://mathoverflow.net/questions/484915
Credit: @Aryan-Poonacha

Quoted ask, with its setting: Let (K, ¯) be a field with involution, D be a division
K-algebra, and A ≅ Mat_n(D) be a simple K-algebra with centre L. Suppose L = K. In this case,
we know if A admits (K, ¯_K)-involution *, then so does D such that (A, *) ≅ Mat_n((D, *)).
Can we extend this result to the case where L ≠ K?
In a comment the asker says that Mat_n((D, σ)) carries the σ-transpose involution.

Left out: the closing reformulation with an involution on L that restricts to the one on K.

Reading. A is taken to be Mat_n(D) itself, n > 0. An involution of a ring R is a ring
isomorphism R ≃+* Rᵐᵒᵖ (an anti-automorphism) that is its own inverse. A (K, ¯)-involution
restricts to ¯ on the scalars K. The σ-transpose involution on Mat_n(D) sends a matrix X to the
matrix with (i, j) entry σ(X j i). (A, *) ≅ Mat_n((D, σ)) means a K-algebra automorphism e of A
with e(X*) = σ-transpose of e(X). The centre of Mat_n(D) is the scalar matrices over the centre
of D, so L ≠ K means that D has a central element outside the image of K. The field and the
division algebra are types in `Type`.

Answer: no. For K = ℝ with the identity involution, D = ℂ and n = 2, the involution
X ↦ adj(X) (the adjugate matrix) of Mat_2(ℂ) fixes no idempotent other than 0 and 1, while every
σ-transpose involution fixes diag(1, 0).

I read the question page and its two comments on 2026-11-29 (UTC). The question had no answers.
The comments clarify the meaning of Mat_n((D, σ)); neither addresses the question. The answer
and the proof here are this submission's own, not taken from the source. The statement below is
the claim as asked; it is false.
-/

namespace OMA.S_mo_484915

theorem main :
    ∀ (K D : Type) [Field K] [DivisionRing D] [Algebra K D] (κ : K ≃+* K),
      Function.Involutive κ →
      (∃ z : D, (∀ d : D, z * d = d * z) ∧ z ∉ Set.range (algebraMap K D)) →
      ∀ n : ℕ, 0 < n →
      ∀ s : Matrix (Fin n) (Fin n) D ≃+* (Matrix (Fin n) (Fin n) D)ᵐᵒᵖ,
        Function.Involutive (fun a => MulOpposite.unop (s a)) →
        (∀ k : K, MulOpposite.unop (s (algebraMap K (Matrix (Fin n) (Fin n) D) k)) =
          algebraMap K (Matrix (Fin n) (Fin n) D) (κ k)) →
        ∃ (t : D ≃+* Dᵐᵒᵖ) (e : Matrix (Fin n) (Fin n) D ≃ₐ[K] Matrix (Fin n) (Fin n) D),
          Function.Involutive (fun d => MulOpposite.unop (t d)) ∧
          (∀ k : K, MulOpposite.unop (t (algebraMap K D k)) = algebraMap K D (κ k)) ∧
          ∀ (a : Matrix (Fin n) (Fin n) D) (i j : Fin n),
            e (MulOpposite.unop (s a)) i j = MulOpposite.unop (t (e a j i)) := by
  sorry

end OMA.S_mo_484915
