import Mathlib

/-!
# Greedy shortest paths for a graph in a metric space
The source's tie-independent greedy rule is equivalent to one local condition. The
ambient distance need only admit a nearest neighbor at each nonterminal step.
The further conclusion answers the question about distortion under the given
unbounded-neighbor-distance hypothesis.

Source: https://mathoverflow.net/questions/285808
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_285808

def nearest {V X : Type} [MetricSpace X] (G : SimpleGraph V) (f : V → X) (v w u : V) :=
  G.Adj v u ∧ ∀ z, G.Adj v z → dist (f u) (f w) ≤ dist (f z) (f w)

inductive Steps {V X : Type} [MetricSpace X] (G : SimpleGraph V) (f : V → X) (w : V) :
    V → ℕ → Prop where
  | stop : Steps G f w w 0
  | step {v u : V} {k : ℕ} : v ≠ w → nearest G f v w u → Steps G f w u k →
      Steps G f w v (k+1)

theorem main : ∀ {V X : Type} [MetricSpace X] (G : SimpleGraph V) (f : V → X) (w : V),
  (∀ v, v ≠ w → ∃ u, nearest G f v w u) →
  (((∀ v, ∃ k, Steps G f w v k) ∧ (∀ v k, Steps G f w v k → k = G.dist v w)) ↔
    ∀ v u, v ≠ w → nearest G f v w u → G.dist u w + 1 = G.dist v w) ∧
  ((∀ B : ℝ, ∃ v u, G.Adj v u ∧ B < dist (f v) (f u)) →
    ¬ ∃ control : ℕ → ℝ, ∀ v u, dist (f v) (f u) ≤ control (G.dist v u)) := by
  sorry

end OMA.S_mo_285808
