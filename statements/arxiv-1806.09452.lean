import Mathlib

/-!
# Minimum degree and size conditions for the proper connection number of graphs

Source: https://arxiv.org/abs/1806.09452
Credit: @synrize

The abstract (Guan, Xue, Cheng, Yang, 2018) defines: an edge-coloured graph `G` is *properly
connected* if every two vertices are connected by a proper path, i.e. a path on which consecutive
edges receive different colours; the *proper connection number* `pc(G)` of a connected graph is the
smallest number of colours needed to make `G` properly connected.

Their main theorem says: let `G` be a connected graph of order `n` and `k >= 3`. If
`|E(G)| >= binom(n - m - (k+1-m)(delta+1), 2) + (k+1-m) binom(delta+1, 2) + k + 2`, where
`delta` is the minimum degree of `G` and `m` is `lfloor k/(delta-1) rfloor` for `delta >= 2`,
then `pc(G) <= k`.  The sentence formalised here is the authors' conjecture that the same size
bound also forces `pc(G) <= 2` in the remaining-parameter regime `k = 2` and `delta >= 3`, where
`m` takes the value `1` if `delta = 3` and `0` if `delta >= 4`:

  If `k = 2`, `delta >= 3`, we conjecture `pc(G) <= 2`, where `m` takes the value `1` if
  `delta = 3` and `0` if `delta >= 4` in the assumption.

Conventions made explicit in the formal statement below:
* `G` is a simple graph of order `n`, taken on the vertex type `Fin n`, as in the paper.
* `delta` is `G.minDegree` and `|E(G)|` is `G.edgeFinset.card`.
* The size bound is written with `Nat.choose` and truncated natural subtraction; the truncation only
  makes the hypothesis read differently for orders `n` too small for the binomial numbers involved
  to be positive (there the hypothesis is empty or the bound is a smaller one).  The paper's bound
  is an ordinary integer bound and the conjecture concerns graphs of unrestricted order `n`.
* `pc(G) <= 2` is stated as the existence of a two-colouring of the edges such that every two
  vertices are joined by a path whose consecutive edges have different colours.  Colours of
  non-edges are irrelevant, so the colouring is given as a function on all unordered pairs
  `Sym2 (Fin n)`; restricted to `G.edgeFinset` it is an edge-colouring with two colours.
-/

open SimpleGraph

namespace OMA.S_arxiv_1806_09452

/-- `G` admits an edge-colouring with two colours such that any two vertices are joined by a
properly coloured path, i.e. a path whose consecutive edges have different colours.  For a
connected graph this says exactly `pc(G) <= 2`. -/
def ProperConnectionLE2 {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ colour : Sym2 V → Fin 2,
    ∀ u v : V, ∃ p : G.Walk u v,
      p.IsPath ∧ List.Chain' (fun e₁ e₂ : Sym2 V => colour e₁ ≠ colour e₂) p.edges

/-- The conjecture of arXiv:1806.09452: for `k = 2` and minimum degree `delta >= 3`, the size
condition
`|E(G)| >= binom(n - m - (3-m)(delta+1), 2) + (3-m) binom(delta+1, 2) + 4`,
with `m = 1` if `delta = 3` and `m = 0` if `delta >= 4`, forces `pc(G) <= 2`. -/
theorem main : ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → 3 ≤ G.minDegree →
      (let δ := G.minDegree
       let m := if δ = 3 then 1 else 0
       Nat.choose (n - m - (3 - m) * (δ + 1)) 2 + (3 - m) * Nat.choose (δ + 1) 2 + 4
         ≤ G.edgeFinset.card) →
      ProperConnectionLE2 G := by
  sorry

end OMA.S_arxiv_1806_09452
