import Mathlib

/-!
# Edge deletions to obtain a k-chordal graph

Source: https://mathoverflow.net/questions/163997
Credit: @strickvl

The source asks for the leading constant in the worst-case deletion bound for
fixed k greater than 3. The normalization here is by n², as in its k = 3 example.
-/

namespace OMA.S_mo_163997

def IsKChordal {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  ∀ (v : Fin n) (w : G.Walk v v), w.IsCycle → w.IsChordless → w.length ≤ k

/-- Least uniform budget of edge deletions for graphs on n vertices. -/
noncomputable def deletionBudget (n k : ℕ) : ℕ :=
  sInf {b : ℕ | ∀ G : SimpleGraph (Fin n), ∃ H : SimpleGraph (Fin n),
    H ≤ G ∧ IsKChordal H k ∧ (G.edgeSet \ H.edgeSet).ncard ≤ b}

theorem main : ∀ k : ℕ, 3 < k →
    Filter.Tendsto (fun n : ℕ => (deletionBudget n k : ℝ) / (n : ℝ)^2)
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_mo_163997
