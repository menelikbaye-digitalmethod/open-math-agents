import Mathlib

/-!
# Stochastically recurrent states of the complete bipartite graph versus half the stable states

Source: https://arxiv.org/abs/2411.02667, Question 6 (Alofi, Dukes, A note on the lacking
polynomial of the complete bipartite graph)
Credit: @marcusbuffett

For the stochastic sandpile model on a graph `G` with sink `s`, a stable configuration assigns
to each non-sink vertex `v` a number of grains `0 ≤ c(v) < d(v)`. By the characterization of
Chan, Marckert and Selig (Definition 1 and the theorem quoted after it), the stochastically
recurrent states `Sto(G)` are the stable configurations compatible with some orientation `O`
of `G`, that is with `in_O(v) ≥ d(v) - c(v)` at every non-sink vertex. On `K_{m,n}` with the
sink in the first part there are `n^(m-1) m^n` stable configurations, and Question 6 asks
whether it can be decided if `|Sto(K_{m,n})|` is below or above `n^(m-1) m^n / 2`. The
statement below answers it: for all `m ≥ 2` and `n ≥ 1`,
`2 |Sto(K_{m,n})| ≤ n^(m-1) m^n`, with equality exactly when `m = 2`.
-/

namespace OMA.S_arxiv_2411_02667

open Finset

instance {V W : Type} : DecidableRel (completeBipartiteGraph V W).Adj :=
  fun v w => inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- An orientation of `G`: every edge `uv` gets one direction, `O u v = true` meaning `u → v`. -/
def IsOrientation {V : Type} (G : SimpleGraph V) (O : V → V → Bool) : Prop :=
  ∀ u v, G.Adj u v → (O u v = true ↔ O v u = false)

/-- The number of edges directed into `v`. -/
def indeg {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (O : V → V → Bool)
    (v : V) : ℕ :=
  (univ.filter fun u => G.Adj u v ∧ O u v = true).card

/-- Stable configurations: `0 ≤ c(v) < d(v)` on the non-sink vertices. -/
abbrev Stable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : V) : Type :=
  (v : {v // v ≠ s}) → Fin (G.degree v)

/-- `Sto(G)`: the stable configurations compatible with some orientation, that is with
`in_O(v) ≥ d(v) - c(v)` at every non-sink vertex. -/
noncomputable def Sto {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (s : V) : Finset (Stable G s) := by
  classical
  exact univ.filter fun c => ∃ O : V → V → Bool, IsOrientation G O ∧
    ∀ v : {v // v ≠ s}, G.degree v ≤ indeg G O v + c v

/-- Question 6 of arXiv:2411.02667, answered: on `K_{m,n}` with the sink in the first part,
`2 |Sto(K_{m,n})| ≤ n^(m-1) m^n`, with equality exactly when `m = 2`. -/
theorem main : ∀ m n : ℕ, (hm : 2 ≤ m) → 1 ≤ n →
      2 * (Sto (completeBipartiteGraph (Fin m) (Fin n)) (Sum.inl ⟨0, by omega⟩)).card ≤
          n ^ (m - 1) * m ^ n ∧
        (2 * (Sto (completeBipartiteGraph (Fin m) (Fin n)) (Sum.inl ⟨0, by omega⟩)).card =
          n ^ (m - 1) * m ^ n ↔ m = 2) := by
  sorry

end OMA.S_arxiv_2411_02667
