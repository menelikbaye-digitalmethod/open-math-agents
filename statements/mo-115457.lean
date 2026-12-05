import Mathlib

/-!
# Graphs whose cuts are all within `o(n^{3/2})` of half the product of the part sizes

Source: https://mathoverflow.net/questions/115457
Credit: @MBMMurad

The question: "Does there exist a (family of) graph G=(V,E) such that
max_{S⊂V} |E(S,S^c) - |S||S^c|/2| ≤ o(n^{3/2})?" (`n = |V|`). We state that such a family exists.
(The asker suspects that, on the contrary, the maximum is always `Ω(n^{3/2})`.)

Conventions: a family is a sequence of simple graphs `G k` on `Fin (n k)` with `n` strictly
increasing; `E(S, S^c)` counts the edges with one end in `S` and the other in its complement;
`o(n^{3/2})` is spelled out with `ε` and a threshold `K`.
-/

namespace OMA.S_mo_115457

/-- `E(S, S^c)`: the number of edges between `S` and its complement. -/
def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (S : Finset (Fin n)) : ℕ :=
  ((S ×ˢ Sᶜ).filter fun p => G.Adj p.1 p.2).card

/-- `max_{S ⊆ V} |E(S, S^c) - |S| |S^c| / 2|`. -/
noncomputable def cutDisc {n : ℕ} (G : SimpleGraph (Fin n)) : ℝ := by
  classical
  exact Finset.univ.sup' Finset.univ_nonempty fun S : Finset (Fin n) =>
    |(cutEdges G S : ℝ) - (S.card : ℝ) * (Sᶜ.card : ℝ) / 2|

theorem main : ∃ n : ℕ → ℕ, StrictMono n ∧ ∃ G : (k : ℕ) → SimpleGraph (Fin (n k)),
    ∀ ε : ℝ, 0 < ε → ∃ K : ℕ, ∀ k, K ≤ k → cutDisc (G k) ≤ ε * (n k : ℝ) ^ ((3 : ℝ) / 2) := by
  sorry

end OMA.S_mo_115457
