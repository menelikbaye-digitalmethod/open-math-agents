import Mathlib

/-!
# The sharp relaxed proximal-point ergodic bound

Source: https://arxiv.org/abs/1905.06030 (Theorem 5.1 and Section 4).
The real inner product absorbs the positive definite metric H in the paper.
Writing G = H⁻¹F preserves each pairing with the original operator F.
-/

open scoped BigOperators InnerProductSpace

namespace OMA.S_arxiv_1905_06030

def monotoneOperator {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) : Prop :=
  ∀ x z, 0 ≤ ⟪x - z, F x - F z⟫_ℝ

def relaxedPath {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → E) (Ω : Set E) (η : ℝ) (N : ℕ) (w q : ℕ → E) : Prop :=
  ∀ k ≤ N, q k ∈ Ω ∧ (∀ z ∈ Ω, 0 ≤ ⟪z - q k, F (q k) + (q k - w k)⟫_ℝ) ∧
    w (k + 1) = w k + η • (q k - w k)

noncomputable def average {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (N : ℕ) (q : ℕ → E) : E :=
  ((N : ℝ) + 1)⁻¹ • ∑ k ∈ Finset.range (N + 1), q k

/-- The upper bound applies to every relaxed proximal trajectory, and each
stepsize and iteration count admits a one-dimensional equality example. -/
theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
        (F : E → E) (Ω : Set E) (η : ℝ) (N : ℕ) (w q : ℕ → E),
      Continuous F → monotoneOperator F → IsClosed Ω → Convex ℝ Ω → Ω.Nonempty →
      0 < η → η < 2 → 0 < N → relaxedPath F Ω η N w q →
      ∀ z ∈ Ω, ⟪average N q - z, F z⟫_ℝ ≤ ‖z - w 0‖ ^ 2 / (2 * (η * (N : ℝ) + 2))) ∧
    (∀ (η : ℝ) (N : ℕ), 0 < η → η < 2 → 0 < N →
      ∃ (F : ℝ → ℝ) (w q : ℕ → ℝ) (z : ℝ),
        Continuous F ∧ monotoneOperator F ∧ F 0 = 0 ∧
        relaxedPath F Set.univ η N w q ∧ z ≠ w 0 ∧
        ⟪average N q - z, F z⟫_ℝ = ‖z - w 0‖ ^ 2 / (2 * (η * (N : ℝ) + 2))) := by
  sorry

end OMA.S_arxiv_1905_06030
