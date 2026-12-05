import Mathlib

/-!
# Block reduction for the hold-out criterion

Jocelyn Nembe, *How far can symmetry help? Phase transitions and symmetry
selection in sparse functional data analysis*, Lemma 8.10, equation (28).
https://arxiv.org/abs/2608.27055

The cyclic levels in the candidate family have nested invariant subspaces.
Their orthogonal projections are represented by self-adjoint idempotent maps
with the absorption identities for nested ranges. The identity is pointwise
in the two hold-out estimates, elements of the real covariance Hilbert space.
-/

namespace OMA.S_arxiv_2608_27055

open scoped InnerProductSpace

theorem main : ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P Q : E →ₗ[ℝ] E)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hQ : ∀ x y, ⟪Q x, y⟫_ℝ = ⟪x, Q y⟫_ℝ)
    (hPP : ∀ x, P (P x) = P x) (hQQ : ∀ x, Q (Q x) = Q x)
    (hPQ : ∀ x, P (Q x) = Q x) (hQP : ∀ x, Q (P x) = Q x) (x y : E),
    ‖P x - y‖ ^ 2 - ‖Q x - y‖ ^ 2 =
      ‖(P - Q) x‖ ^ 2 - 2 * ⟪(P - Q) x, (P - Q) y⟫_ℝ := by
  sorry

end OMA.S_arxiv_2608_27055
