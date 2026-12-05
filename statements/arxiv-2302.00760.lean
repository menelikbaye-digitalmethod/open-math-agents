import Mathlib

/-!
# Open neighborhoods in regular trees

Source: https://arxiv.org/abs/2302.00760, Proposition 4.1 of
*Random walks on regular trees can not be slowed down*,
by Omer Angel, Jacob Richey, Yinon Spinka, and Amir Yehudayoff.

Every nonempty finite set `J` of vertices in a `d`-regular tree has open
neighborhood of size at least `1 + (d - 1) * |J|`. The open neighborhood
consists of every vertex with a neighbor in `J`, including any such vertices
that happen to belong to `J`.
-/

namespace OMA.S_arxiv_2302_00760

theorem main : ∀ {V : Type} [DecidableEq V] (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ), 2 ≤ d → G.IsTree → (∀ v, G.degree v = d) →
    ∀ J : Finset V, J.Nonempty →
      1 + (d - 1) * J.card ≤ (J.biUnion (fun u => G.neighborFinset u)).card := by
  sorry

end OMA.S_arxiv_2302_00760
