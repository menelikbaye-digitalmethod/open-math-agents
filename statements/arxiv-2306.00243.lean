import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Data.Complex.Basic

/-!
# Even-order Steiner distance hyperdeterminants

Source: https://arxiv.org/abs/2306.00243, Conjecture 1 (nonvanishing at even orders).
Credit: @marcusbuffett

Every edge of a tree contributes one to the Steiner distance exactly when the
terminals meet both components after that edge is deleted. Thus the contribution
of a cut to the derivative at vertex v, divided by the tensor order, is the
total coordinate sum to the power k-1 minus the coordinate sum on the side
containing v to the same power. By Theorem 1.1 of the source, the hyperdeterminant
is nonzero exactly when these normalized derivatives have no nonzero common
zero over the complex numbers.
-/

open scoped BigOperators

namespace OMA.S_arxiv_2306_00243

noncomputable def sideSum {V : Type} [Fintype V] (G : SimpleGraph V)
    (x : V → ℂ) (e : Sym2 V) (v : V) : ℂ := by
  classical
  exact ∑ w ∈ Finset.univ.filter ((G.deleteEdges {e}).Reachable v), x w

noncomputable def derivative {V : Type} [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (x : V → ℂ) (v : V) : ℂ := by
  classical
  exact ∑ e ∈ G.edgeSet.toFinite.toFinset, ((∑ w, x w) ^ (k - 1) -
    sideSum G x e v ^ (k - 1))

theorem main :
    ∀ (V : Type) [Fintype V], 3 ≤ Fintype.card V →
      ∀ (k : ℕ), 2 ≤ k → Even k →
        ∀ (G : SimpleGraph V), G.IsTree →
          ∀ (x : V → ℂ), (∀ v, derivative G k x v = 0) → x = 0 := by
  sorry

end OMA.S_arxiv_2306_00243
