import Mathlib

/-! Source: https://mathoverflow.net/questions/79198 -/

namespace OMA.S_mo_79198

open SimpleGraph

/-- Tree distance between the unordered endpoints of an edge. -/
noncomputable def edgeDistance {V : Type*} (T : SimpleGraph V) : Sym2 V → ℕ :=
  Sym2.lift ⟨T.dist, fun _ _ => dist_comm⟩

/-- Minimum over all spanning trees of the sum of their distances on graph edges. -/
noncomputable def minStretch {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  letI := Fintype.ofFinite G.edgeSet
  sInf {s | ∃ T : SimpleGraph V, T ≤ G ∧ T.IsTree ∧
    s = ∑ e ∈ G.edgeFinset, edgeDistance T e}

/-- A girth lower bound on the minimum total stretch of a spanning tree. -/
theorem main : ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.Connected →
    (Fintype.card V - 1) +
      (G.girth - 1) * (Nat.card G.edgeSet - (Fintype.card V - 1)) ≤ minStretch G := by sorry

end OMA.S_mo_79198
