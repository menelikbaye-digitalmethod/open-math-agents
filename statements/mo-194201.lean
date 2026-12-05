import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Characterizing graphs with k edge-disjoint minimum diameter spanning trees

Source: https://mathoverflow.net/questions/194201

For finite undirected simple graphs, distances and diameters count edges. The minimum
diameter of a spanning tree is characterized by a vertex or an edge in the input graph.
If the center is a vertex, its cost is twice the maximum distance to it. If the center
is an edge, its cost is one plus twice the maximum distance to its nearer endpoint.

For a packing, choose a vertex or edge center and a nonnegative level for every vertex
in each proposed tree. The center has level zero. Every vertex other than the first
center endpoint requests one incident edge. The second endpoint, when distinct, must
use the center edge. All other requests can use an edge to a vertex one level lower.
Hall's inequalities test whether the requests across all trees can use distinct edges.
The levels satisfy the same diameter bound as the optimum computed in the input graph.
-/

namespace OMA.S_mo_194201

universe u

variable {V : Type*}

/-- An edge center adds one edge to the diameter bound. -/
noncomputable def centerCharge (a b : V) : ℕ := by
  classical
  exact if a = b then 0 else 1

/-- The input graph admits a center with cost at most the given bound. -/
def CenterBound (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ a b : V, (a = b ∨ G.Adj a b) ∧
    ∀ v, 2 * min (G.dist v a) (G.dist v b) + centerCharge a b ≤ d

/-- The levels are zero exactly at the center and satisfy the diameter bound. -/
def CenterLevels (a b : V) (d : ℕ) (level : V → ℕ) : Prop :=
  (∀ v, level v = 0 ↔ v = a ∨ v = b) ∧
    ∀ v, 2 * level v + centerCharge a b ≤ d

/-- A permissible edge from a vertex that requests an edge. -/
def Allowed (G : SimpleGraph V) (a b : V) (level : V → ℕ) (v w : V) : Prop :=
  G.Adj v w ∧ (v = b → w = a) ∧ (v ≠ b → level w + 1 = level v)

/-- Each vertex other than the first center endpoint of a tree requests an edge. -/
def Request {k : ℕ} (a : Fin k → V) := {p : Fin k × V // p.2 ≠ a p.1}

noncomputable def edgeChoices [Finite V] {k : ℕ} (G : SimpleGraph V)
    (a b : Fin k → V) (level : Fin k → V → ℕ) (p : Request a) : Finset (Sym2 V) := by
  classical
  letI := Fintype.ofFinite V
  exact Finset.univ.filter fun e =>
    ∃ w, e = s(p.val.2, w) ∧ Allowed G (a p.val.1) (b p.val.1) (level p.val.1) p.val.2 w

/-- A criterion stated entirely in terms of the input graph, levels, and edge sets. -/
def HallPacking [Finite V] (G : SimpleGraph V) (k d : ℕ) : Prop := by
  classical
  exact ∃ (a b : Fin k → V) (level : Fin k → V → ℕ),
    (∀ i, CenterLevels (a i) (b i) d (level i)) ∧
    ∀ S : Finset (Request a), S.card ≤ (S.biUnion (edgeChoices G a b level)).card

/-- The graph has k edge-disjoint minimum diameter spanning trees exactly when
the center and Hall conditions hold at the least feasible diameter bound. -/
theorem main : ∀ {V : Type u} [Finite V] (G : SimpleGraph V) (k : ℕ),
    (∃ T : Fin k → SimpleGraph V,
      (∀ i, T i ≤ G ∧ (T i).IsTree ∧
        ∀ U : SimpleGraph V, U ≤ G → U.IsTree → (T i).diam ≤ U.diam) ∧
      Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet)) ↔
    k = 0 ∨ G.Connected ∧ ∃ d, IsLeast {d | CenterBound G d} d ∧ HallPacking G k d := by
  sorry

end OMA.S_mo_194201
