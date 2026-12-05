import Mathlib

/-!
# Hyperbolic decay of transition probability for random walks on infinite graphs

Source: https://mathoverflow.net/questions/267118
Credit: @Nekonomist

Question (MathOverflow 267118, 2017; CC BY-SA 3.0). Consider a nearest-neighbor (or say simple)
random walk on a connected graph `G` with infinitely many vertices, each of finite degree. Let
`P^n_{o,o}` be the probability that the random walk started at the vertex `o` is back at `o`
after `n` steps, and write `a_n ∼ b_n` for `lim_n a_n / b_n = 1`. Are there examples of graphs
`G` for which `P^n_{o,o} ∼ c n^{-α}` (or `P^{2n}_{o,o} ∼ c n^{-α}` if `G` is bipartite), with a
constant `c > 0`, for every `α` in the full range of the interval `(0, 1)`?

`main` states that the answer is yes.

Translation choices:
* the walk is the simple random walk: from `u` it moves to each neighbour with probability
  `1 / deg u` (the source's "or say simple");
* `P^n_{o,o}` is `returnProb G o n`, the sum over the closed walks of length `n` at `o` of the
  product of the step probabilities. It is a finite sum because `G` is locally finite;
* "a connected graph with infinite vertices where each vertex has a finite degree" is a
  `SimpleGraph` on an infinite type that is connected and locally finite;
* `a_n ∼ b_n` is written exactly as in the source, as `a_n / b_n → 1`;
* the parenthetical alternative is read as: for a bipartite `G` (where `P^n_{o,o} = 0` for odd
  `n`) the relation required is `P^{2n}_{o,o} ∼ c n^{-α}`, otherwise it is `P^n_{o,o} ∼ c n^{-α}`;
* the graph, the vertex `o` and `c` may depend on `α`.
-/

namespace OMA.S_mo_267118

open Filter Topology

open scoped Classical in
/-- The `n`-step return probability `P^n_{o,o}` of the simple random walk on a locally finite
graph: the sum over closed walks of length `n` at `o` of the product of the probabilities
`1 / deg u` of their steps. -/
noncomputable def returnProb {V : Type} (G : SimpleGraph V) [G.LocallyFinite] (o : V) (n : ℕ) :
    ℝ :=
  ∑ w ∈ G.finsetWalkLength n o o, (w.darts.map fun d ↦ ((G.degree d.fst : ℝ))⁻¹).prod

open scoped Classical in
/-- For every `α ∈ (0, 1)` there is an infinite, connected, locally finite graph `G`, a vertex
`o` and a constant `c > 0` such that `P^{2n}_{o,o} ∼ c n^{-α}` if `G` is bipartite and
`P^n_{o,o} ∼ c n^{-α}` otherwise. -/
theorem main :
    ∀ α : ℝ, 0 < α → α < 1 →
      ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite) (o : V),
        Infinite V ∧ G.Connected ∧ ∃ c : ℝ, 0 < c ∧
          if G.IsBipartite then
            Tendsto (fun n : ℕ ↦ returnProb G o (2 * n) / (c * (n : ℝ) ^ (-α))) atTop (𝓝 1)
          else
            Tendsto (fun n : ℕ ↦ returnProb G o n / (c * (n : ℝ) ^ (-α))) atTop (𝓝 1) := by
  sorry

end OMA.S_mo_267118
