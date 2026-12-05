import Mathlib

/-!
# Bunkbed Conjecture

Formalizes the general Bunkbed Conjecture (Conjecture 1.1 of Hollom, arXiv:2302.00031,
originally posed by Kasteleyn in 1985): for any finite simple graph `G = (V, E)`,
any symmetric edge-probability function `p : E(G^±) → [0, 1]` on the bunkbed graph
`G^± = G □ K_2` (satisfying `p(x_- y_-) = p(x_+ y_+)` for every edge `xy ∈ E`),
and any vertices `u, v ∈ V`, the percolation probability from `u_-` to `v_-` is at
least the percolation probability from `u_-` to `v_+`.

Source: https://arxiv.org/abs/2302.00031
Credit: @CydeWeys
-/

namespace OMA.S_arxiv_2302_00031

/-- The bunkbed graph `G^± = G □ K_2` on `V × Bool`, containing two horizontal copies of `G`
(`false` and `true`) and all vertical posts connecting `(v, false)` and `(v, true)`. -/
def bunkbed {V : Type} (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm := ⟨fun _ _ h =>
    h.elim (fun ⟨hb, ha⟩ => Or.inl ⟨hb.symm, ha.symm⟩)
      (fun ⟨hv, hb⟩ => Or.inr ⟨hv.symm, hb.symm⟩)⟩
  loopless := ⟨fun x h => h.elim (fun ⟨_, ha⟩ => G.loopless.irrefl x.1 ha) (fun ⟨_, hb⟩ => hb rfl)⟩

/-- An edge-probability assignment `p : Sym2 (V × Bool) → ℝ` on `bunkbed G` is valid and
symmetric if all edge probabilities lie in `[0, 1]` and horizontal edges have equal
probabilities in both copies. -/
def IsSymmetricProb {V : Type} (G : SimpleGraph V) (p : Sym2 (V × Bool) → ℝ) : Prop :=
  (∀ e ∈ (bunkbed G).edgeSet, 0 ≤ p e ∧ p e ≤ 1) ∧
    (∀ u v : V, G.Adj u v → p s((u, false), (v, false)) = p s((u, true), (v, true)))

/-- The open subgraph of `bunkbed G` induced by a Boolean edge configuration `ω`. -/
def openSubgraph {V : Type} (G : SimpleGraph V) (ω : Sym2 (V × Bool) → Bool) :
    SimpleGraph (V × Bool) where
  Adj x y := (bunkbed G).Adj x y ∧ ω s(x, y) = true
  symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
  loopless := ⟨fun x h => (bunkbed G).loopless.irrefl x h.1⟩

section
open scoped Classical

/-- The probability that `s` and `t` are connected under independent bond percolation on
`bunkbed G` with edge probabilities `p`. -/
noncomputable def connectProb {V : Type} [Fintype V] (G : SimpleGraph V)
    (p : Sym2 (V × Bool) → ℝ) (s t : V × Bool) : ℝ :=
  ∑ ω : (bunkbed G).edgeFinset → Bool,
    if (openSubgraph G (fun e => if h : e ∈ (bunkbed G).edgeFinset then ω ⟨e, h⟩ else false)).Reachable s t
    then ∏ e : (bunkbed G).edgeFinset, if ω e then p e.1 else 1 - p e.1
    else 0

end

/-- Kasteleyn's Bunkbed Conjecture (Conjecture 1.1 of arXiv:2302.00031): for any finite simple
graph `G`, any symmetric edge-probability assignment `p` on `bunkbed G`, and any `u, v : V`,
`P_p(u_- ↔ v_-) ≥ P_p(u_- ↔ v_+)`. -/
theorem main :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (p : Sym2 (V × Bool) → ℝ),
      IsSymmetricProb G p →
        ∀ u v : V,
          connectProb G p (u, false) (v, false) ≥ connectProb G p (u, false) (v, true) := by
  sorry

end OMA.S_arxiv_2302_00031
