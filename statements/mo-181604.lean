import Mathlib

/-!
An ordered palette of C colors admits a labeling whose color difference on
every edge is at least k exactly when the graph admits an ordinary proper
coloring with ⌊(C − 1)/k⌋ + 1 colors. Thus the cases k = 1 and k > 1 both
reduce to ordinary graph coloring, and the attainable thresholds determine
the optimum on every finite graph with an edge.

Source: https://mathoverflow.net/questions/181604
-/

namespace OMA.S_mo_181604

theorem main : ∀ (V : Type*) (G : SimpleGraph V) (C k : ℕ), 0 < C → 0 < k →
    ((∃ c : V → Fin C, ∀ u v, G.Adj u v → k ≤ Nat.dist (c u).val (c v).val) ↔
      G.Colorable ((C - 1) / k + 1)) := by sorry

end OMA.S_mo_181604
