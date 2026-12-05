import Mathlib

namespace OMA.S_arxiv_2207_11505

/-- A set is increasing if moving right within it also moves strictly up. -/
def Increasing (S : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 < q.2

/-- Proposition 3.6 of Jonas Sjöstrand, *Monotone Subsequences in Locally Uniform
Random Permutations* (https://arxiv.org/abs/2207.11505). A finite set of points with
distinct horizontal and vertical coordinates is a union of `k` decreasing sets exactly
when every increasing subset has at most `k` points. The decreasing sets are represented
by the color classes of a map to `Fin k`, with empty color classes allowed. -/
theorem main :
    ∀ (P : Finset (ℝ × ℝ)) (k : ℕ),
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2) →
      ((∃ color : {p // p ∈ P} → Fin k,
        ∀ p q, color p = color q → p.val.1 < q.val.1 → q.val.2 < p.val.2) ↔
        ∀ S ⊆ P, Increasing S → S.card ≤ k) := by
  sorry

end OMA.S_arxiv_2207_11505
