import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Pi

/-!
# Regularizing a graph while preserving its adjacency spectrum

Source: Chaithanya, https://mathoverflow.net/questions/461669.

The injective linear intertwiner embeds each adjacency eigenspace into the
corresponding eigenspace of the regular graph. The vertex embedding exhibits
an induced copy of the original graph.
-/

namespace OMA.S_mo_461669

open Matrix

theorem main :
    ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ),
      2 ≤ d → (∀ v, G.degree v ≤ d) →
    ∃ (W : Type) (wFin : Fintype W) (H : SimpleGraph W) (hAdj : DecidableRel H.Adj),
      letI := wFin
      letI := hAdj
      ∃ (ι : V ↪ W) (T : (V → ℝ) →ₗ[ℝ] (W → ℝ)),
        (∀ v w, H.Adj (ι v) (ι w) ↔ G.Adj v w) ∧
        (∀ w, H.degree w = d) ∧ Function.Injective T ∧
        ∀ f : V → ℝ, H.adjMatrix ℝ *ᵥ T f = T (G.adjMatrix ℝ *ᵥ f) := by
  sorry

end OMA.S_mo_461669
