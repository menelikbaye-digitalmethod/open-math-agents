import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card

/-!
# Special vertices in chordal graphs

Source: https://mathoverflow.net/questions/277808
Credit: @marcusbuffett

For finite graphs, chordality is equivalently the existence of a perfect
elimination ordering. The degree is the number of vertices in the neighborhood.
-/

namespace OMA.S_mo_277808

/-- A perfect elimination ordering witnesses that the graph is chordal. -/
def Chordal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ e : Equiv.Perm (Fin n), ∀ i j k, i < j → i < k → j ≠ k →
    G.Adj (e i) (e j) → G.Adj (e i) (e k) → G.Adj (e j) (e k)

noncomputable def goodCount {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun v =>
    (G.neighborSet v).ncard ≤ k * (G.induce (G.neighborSet v)).cliqueNum).card

theorem main : ∀ k : ℕ, ∃ ε : ℝ, 0 < ε ∧
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)), Chordal G →
      ε * (n : ℝ) ≤ (goodCount G k : ℝ) := by
  sorry

end OMA.S_mo_277808
