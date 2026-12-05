import Mathlib

/-!
# The Landweber step of a cutter is a cutter

Mark Brooke, Yair Censor, and Aviv Gibali, *Dynamic string-averaging CQ-methods
for the split feasibility problem with percentage violation constraints arising
in radiation therapy treatment planning*, Lemma 2(iii).
https://arxiv.org/abs/1911.12041

If a target-space operator is a cutter and has a fixed point in the range
of the bounded linear map A, the associated Landweber operator in the
source space is a cutter for every step size in (0, 1 / ‖A‖²).
The common feasibility hypothesis in the paper supplies such a fixed point
for each of its Landweber operators.
-/

namespace OMA.S_arxiv_1911_12041

open scoped InnerProductSpace

def Cutter {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (T : X → X) : Prop :=
  (∃ w, T w = w) ∧ ∀ x w, T w = w → ⟪T x - x, T x - w⟫_ℝ ≤ 0

theorem main : ∀ (H K : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]
    (A : H →L[ℝ] K) (T : K → K) (γ : ℝ),
    0 < γ → γ < 1 / ‖A‖ ^ 2 → Cutter T → (∃ w, T (A w) = A w) →
    Cutter (fun x => x - γ • A.adjoint (A x - T (A x))) := by
  sorry

end OMA.S_arxiv_1911_12041
