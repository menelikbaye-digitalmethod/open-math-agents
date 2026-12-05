import Mathlib

/-!
# Finite point configurations in the plane, rigidity and Erdős problems

Source: https://arxiv.org/abs/1805.08065 (v1, 2018), A. Iosevich and J. Passant,
*Finite point configurations in the plane, rigidity and Erdős problems*.
Credit: @lightsmite

Definitions of the paper (Section 1.1): `K_{k+1}` is the complete graph on `{1, ..., k+1}` and
`G_{k+1,m}` a subgraph with `k + 1` vertices and `m` edges. For a `(k+1)`-tuple
`x = (x₁, ..., x_{k+1})` of points of `ℝ^d`, its `G_{k+1,m}`-distance is
`f_G(x) = (|xᵢ - xⱼ|)_{ij ∈ G}`, and `Δ(G_{k+1,m}, X)` is the set of `G`-distances of the tuples
in `X`; the paper takes `X = E^{k+1}`. `X ≲ Y` (controlling parameter `R`) means: for every
`ε > 0` there is `C_ε > 0` with `X ≤ C_ε R^ε Y`.

Conjecture 1.22 (= Conjecture 1.7), quoted: "Let E be a finite set in the plane of size n and
G_{k+1,m} be a connected graph on k + 1 vertices having m edges. Then |Δ(G_{k+1,m}, E^{k+1})| ≳ n^k."

The paper proves it for minimally infinitesimally rigid graphs and assuming the Erdős pinned
distance conjecture. Known later: `k = 1` is Guth–Katz; Rudnev (arXiv:1902.05791) proved the
hinge (2-edge path) case and Passant (arXiv:2010.14210) every graph with a Hamiltonian path, up
to polylogarithmic factors. No proof for all connected graphs (e.g. stars) is known to us.

Formalization notes.
* The plane is `EuclideanSpace ℝ (Fin 2)` with its Euclidean `dist`; the vertices are
  `Fin (k + 1)` and `G` is any connected simple graph on them (`m` is its number of edges and
  plays no further role). `k ≥ 1`, as in the paper ("Let k ≥ 1").
* The `G`-distance of `x : Fin (k + 1) → ℝ²` is recorded as the function
  `(i, j) ↦ |x i - x j|` if `i j` is an edge of `G`, and `0` otherwise. Two tuples have the same
  such function exactly when they have the same edge distances, so the number of distinct
  values equals `|Δ(G, E^{k+1})|`. All tuples in `E^{k+1}` count, repeated points included,
  as in `X = E^{k+1}`.
* `n^k ≲ |Δ|` with controlling parameter `n = |E|` is: for every `ε > 0` there is `C > 0` with
  `n^k ≤ C n^ε |Δ(G, E^{k+1})|` for all finite `E`. The constant may depend on `G` (fixed)
  and `ε`, not on `E`. For `E = ∅` both sides are `0`.
* Numerical sanity check: on `m × m` grids (`m ≤ 5`) and random sets the computed
  `|Δ(G, E^{k+1})|` for `K₂`, the 2-edge path, the triangle and the 3-edge star stays between
  `0.24 n^k` and `n^{k+1}`, consistent with the claimed order.
-/

namespace OMA.S_arxiv_1805_08065

/-- The Euclidean plane `ℝ²`. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The `G`-distance of the tuple `x`: `|x i - x j|` on the edges `i j` of `G`, `0` elsewhere. -/
noncomputable def graphDistance {k : ℕ} (G : SimpleGraph (Fin (k + 1)))
    (x : Fin (k + 1) → Plane) : Fin (k + 1) → Fin (k + 1) → ℝ :=
  fun i j => by classical exact if G.Adj i j then dist (x i) (x j) else 0

/-- `Δ(G, E^{k+1})`: the set of `G`-distances of all `(k+1)`-tuples of points of `E`. -/
def graphDistanceSet {k : ℕ} (G : SimpleGraph (Fin (k + 1))) (E : Finset Plane) :
    Set (Fin (k + 1) → Fin (k + 1) → ℝ) :=
  graphDistance G '' {x | ∀ i, x i ∈ E}

/-- Conjecture 1.22 of Iosevich and Passant: for every connected graph `G` on `k + 1` vertices
and every finite `E ⊂ ℝ²` of size `n`, `|Δ(G, E^{k+1})| ≳ n^k`. -/
theorem main :
    ∀ k : ℕ, 1 ≤ k → ∀ G : SimpleGraph (Fin (k + 1)), G.Connected →
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ E : Finset Plane,
        (E.card : ℝ) ^ k ≤ C * (E.card : ℝ) ^ ε * ((graphDistanceSet G E).ncard : ℝ) := by
  sorry

end OMA.S_arxiv_1805_08065
