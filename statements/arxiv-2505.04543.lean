import Mathlib

/-!
# Proper h-conflict-free colourings with h * Delta + 1 colours

Source: https://arxiv.org/abs/2505.04543
(Chuet, Dai, Ouyang, Pirot, New bounds for proper h-conflict-free colourings)
Credit: @faddat

From the abstract. A proper k-colouring of a graph G is called h-conflict-free if every
vertex v has at least min{h, deg(v)} colours appearing exactly once in its neighbourhood.
Let chi_pcf^h(G) denote the minimum k such that such a colouring exists. We conjecture
that for every h >= 1 and every graph G of maximum degree Delta sufficiently large, the
bound chi_pcf^h(G) <= h * Delta + 1 should hold, which would be tight.

Sufficiently large is read as: for every h there is a threshold Delta_0(h) such that the
bound holds for every finite graph of maximum degree Delta >= Delta_0(h).
-/

namespace OMA.S_arxiv_2505_04543

/-- Conjecture: for every `h ≥ 1` there is `Δ₀` such that every finite graph `G` of
maximum degree `Δ ≥ Δ₀` has a proper colouring with `h Δ + 1` colours in which every
vertex `v` sees at least `min h (deg v)` colours exactly once in its neighbourhood. -/
theorem main : ∀ h : ℕ, 0 < h → ∃ Δ₀ : ℕ,
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      Δ₀ ≤ G.maxDegree →
      ∃ c : G.Coloring (Fin (h * G.maxDegree + 1)), ∀ v : V,
        min h (G.degree v) ≤
          (Finset.univ.filter (fun col : Fin (h * G.maxDegree + 1) =>
            ((G.neighborFinset v).filter (fun u => c u = col)).card = 1)).card := by
  sorry

end OMA.S_arxiv_2505_04543
