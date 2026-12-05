import Mathlib

/-!
# Distinct classes of three-threshold graphs

Source: https://arxiv.org/abs/1905.00099, Corollary 4 (Gregory J. Puleo).
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_1905_00099

/-- The graph has a threshold representation with thresholds −1, 1, and t. -/
def HasThreshold {V : Type} (G : SimpleGraph V) (t : ℝ) : Prop :=
  ∃ rank : V → ℝ, ∀ u v, u ≠ v →
    (G.Adj u v ↔ (-1 ≤ rank u + rank v ∧ rank u + rank v < 1) ∨ t ≤ rank u + rank v)

/-- The classes with third thresholds 2^k, for k at least three, are pairwise distinct. -/
theorem main :
    ∀ k l : ℕ, 3 ≤ k → k < l →
      ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V),
        HasThreshold G ((2 : ℝ)^l) ∧ ¬ HasThreshold G ((2 : ℝ)^k) := by
  sorry

end OMA.S_arxiv_1905_00099
