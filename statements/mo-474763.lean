import Mathlib

/-!
# Planar graphs with prescribed spanning tree counts and polynomially many vertices

Source: https://mathoverflow.net/questions/474763
-- Credit: @max-otc

Let `T_n = {0, 1, 3, 4, ..., 2^n - 1}` (note there is no `2`). The question asks for the minimum
number of vertices `m` such that for every `i ∈ T_n` there is a planar graph on `m` vertices
with exactly `i` spanning trees, and whether `m = O(poly(n))`.

The claim stated here is the affirmative answer: there is a polynomial bound such that for every
`n` there is an `m` within that bound for which every `i ∈ T_n` is the number of spanning trees
of some planar graph on exactly `m` vertices. The open-ended request for the exact value of the
minimum `m` is not a precise claim and is not formalised.

Conventions:
* Graphs are simple graphs (`SimpleGraph (Fin m)`), which is consistent with the exclusion of `2`.
* `T_n` is the set of natural numbers `i < 2^n` with `i ≠ 2`.
* `O(poly(n))` is expressed as `m ≤ C * n ^ k + C` for constants `C`, `k` independent of `n`.
* Planarity is the existence of a drawing in the plane `ℝ × ℝ`: vertices are distinct points,
  each edge is a simple path joining its endpoints, no edge path passes through any other vertex,
  and paths of distinct edges can meet only at vertex points.
* A spanning tree of `G` is a subgraph of `G` on the whole vertex set which is a tree.
-/

namespace OMA.S_mo_474763

/-- `G` is planar: it has a crossing-free drawing in the plane, with vertices drawn as distinct
points and edges as simple paths. -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (p : V → ℝ × ℝ) (γ : ∀ u v : V, G.Adj u v → Path (p u) (p v)),
    Function.Injective p ∧
    (∀ (u v : V) (h : G.Adj u v), Function.Injective (γ u v h)) ∧
    (∀ (u v : V) (h : G.Adj u v) (w : V) (t : unitInterval),
      γ u v h t = p w → w = u ∨ w = v) ∧
    (∀ (u v : V) (h : G.Adj u v) (x y : V) (h' : G.Adj x y) (s t : unitInterval),
      s(u, v) ≠ s(x, y) → γ u v h s = γ x y h' t → ∃ w : V, γ u v h s = p w)

/-- The number of spanning trees of `G`: subgraphs of `G`, on the same vertex set, that are
trees. -/
noncomputable def spanningTreeCount {V : Type*} (G : SimpleGraph V) : ℕ :=
  Nat.card {H : SimpleGraph V // H ≤ G ∧ H.IsTree}

theorem main :
    ∃ C k : ℕ, ∀ n : ℕ, ∃ m : ℕ, m ≤ C * n ^ k + C ∧
      ∀ i : ℕ, i < 2 ^ n → i ≠ 2 →
        ∃ G : SimpleGraph (Fin m), IsPlanar G ∧ spanningTreeCount G = i := by
  sorry

end OMA.S_mo_474763
