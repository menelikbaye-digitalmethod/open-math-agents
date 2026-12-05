import Mathlib

/-!
# Minimum number of Hamilton cycles in a 4-connected planar triangulation

Source: https://mathoverflow.net/questions/262603
-- Credit: @max-otc

Hakimi, Schmeichel and Thomassen conjectured that the smallest number of Hamilton cycles
that a 4-connected planar triangulation on `n` vertices can have is `2(n-2)(n-4)`, and that
the unique example realising this is the complete join of `2K_1` (two isolated vertices) to
a cycle of length `n-2`.

Conventions:
* Mathlib has no planarity notion, so planarity is defined by Kuratowski's theorem: a finite
  graph is planar iff it has no subgraph that is a subdivision of `K_5` or `K_{3,3}`.
* A planar triangulation (every face a triangle) on at least 3 vertices is exactly a
  maximal planar graph: planar, and adding any missing edge destroys planarity.
* 4-connected: more than 4 vertices, and deleting any set of fewer than 4 vertices leaves a
  connected graph.
* A Hamilton cycle of `G` is a spanning connected 2-regular subgraph of `G`; cycles are
  counted as subgraphs (undirected, unrooted).
* `doubleWheel n` on `Fin n`: vertices `0, 1` are the two non-adjacent apexes, and the
  vertices `2, ..., n-1` form a cycle of length `n-2`, each joined to both apexes.
* The claim is for every `n`: every 4-connected planar triangulation on `n` vertices has at
  least `2(n-2)(n-4)` Hamilton cycles, with equality iff it is isomorphic to `doubleWheel n`.
-/

namespace OMA.S_mo_262603

/-- `G` contains a subgraph that is a subdivision of `H`: branch vertices are embedded
injectively, each edge of `H` becomes a path in `G`, these paths avoid the branch vertices
internally, and paths for distinct edges are internally vertex-disjoint. -/
def ContainsSubdivision {W V : Type} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧
    ∃ P : ∀ u v : W, H.Adj u v → G.Walk (f u) (f v),
      (∀ u v h, (P u v h).IsPath) ∧
      (∀ u v h, ∀ x ∈ (P u v h).support.tail.dropLast, x ∉ Set.range f) ∧
      (∀ u v h u' v' h', s(u, v) ≠ s(u', v') →
        ∀ x ∈ (P u v h).support.tail.dropLast, x ∉ (P u' v' h').support.tail.dropLast)

/-- Planarity via Kuratowski: no subdivision of `K_5` or `K_{3,3}`. -/
def IsPlanar {V : Type} (G : SimpleGraph V) : Prop :=
  ¬ ContainsSubdivision (⊤ : SimpleGraph (Fin 5)) G ∧
  ¬ ContainsSubdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- Planar triangulation (on at least 3 vertices): maximal planar graph. -/
def IsPlanarTriangulation {V : Type} (G : SimpleGraph V) : Prop :=
  IsPlanar G ∧ ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    ¬ IsPlanar (G ⊔ SimpleGraph.fromEdgeSet {s(u, v)})

/-- 4-connectedness. -/
def IsFourConnected {V : Type} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 < Fintype.card V ∧
    ∀ S : Finset V, S.card < 4 → (G.induce ((S : Set V)ᶜ)).Connected

/-- The set of Hamilton cycles of `G`, as spanning connected 2-regular subgraphs. -/
def hamCycles {V : Type} (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {H | H ≤ G ∧ H.Connected ∧ ∀ v, (H.neighborSet v).ncard = 2}

/-- The complete join of two isolated vertices `0, 1` to a cycle on `2, ..., n-1`. -/
def doubleWheel (n : ℕ) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun u v =>
    (u.val < 2 ∧ 2 ≤ v.val) ∨
    (2 ≤ u.val ∧ 2 ≤ v.val ∧ (u.val - 2 + 1) % (n - 2) = v.val - 2)

theorem main :
    ∀ n : ℕ, ∀ G : SimpleGraph (Fin n),
      IsPlanarTriangulation G → IsFourConnected G →
        2 * (n - 2) * (n - 4) ≤ (hamCycles G).ncard ∧
        ((hamCycles G).ncard = 2 * (n - 2) * (n - 4) ↔ Nonempty (G ≃g doubleWheel n)) := by
  sorry

end OMA.S_mo_262603
