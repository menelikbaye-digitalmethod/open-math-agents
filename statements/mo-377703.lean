import Mathlib

/-!
# Minimum spanning tree and minimum weight triangulation

Source: https://mathoverflow.net/questions/377703
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

For a planar point set `P`, every edge of a minimum spanning tree `MST(P)` is an edge of the
Delaunay triangulation `DT(P)`, so `card_E(MST(P) ∩ DT(P)) = n - 1`. The source asks what is known
about `card_E(MST(P) ∩ MWT(P))` for a minimum weight triangulation `MWT(P)`, that is, whether a
similar result holds. `main` states the analogue of the Delaunay fact in its weakest form: for every
nonempty finite planar point set in general position, some minimum spanning tree and some minimum
weight triangulation share `n - 1` edges, i.e. some minimum spanning tree is contained in some
minimum weight triangulation. A point set may have several of each; asking for one favourable pair
means that a counterexample shows the analogue fails however ties are broken.

Conventions.
* The points are `P : Fin n → ℝ²`, pairwise distinct and in general position (no three collinear),
  the usual setting for minimum weight triangulations.
* An edge is an unordered pair `s(a, b)` of distinct indices, drawn as the segment from `P a` to
  `P b`, of weight its length `dist (P a) (P b)`. The weight of a set of edges is the sum.
* A spanning tree is a set of `n - 1` edges forming a connected graph on all `n` points (for
  `n - 1` edges this is the same as being a tree). A minimum spanning tree has minimum weight among
  spanning trees.
* A set of edges is non-crossing when any two distinct edges meet only at a common endpoint. A
  triangulation is a maximal non-crossing set of edges: adding any other edge creates a crossing.
  A minimum weight triangulation has minimum weight among triangulations.
* `card_E(T ∩ M)` is the number of edges in both. For `n ≥ 1` a spanning tree exists (for `n = 0`
  the empty graph is not connected), hence the hypothesis `1 ≤ n`.
-/

namespace OMA.S_mo_377703

open Set

/-- The length of an edge. -/
noncomputable def len {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Sym2 (Fin n) → ℝ :=
  Sym2.lift ⟨fun a b => dist (P a) (P b), fun a b => dist_comm (P a) (P b)⟩

/-- The weight of a set of edges. -/
noncomputable def weight {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (E : Finset (Sym2 (Fin n))) : ℝ :=
  ∑ e ∈ E, len P e

/-- No three of the points are collinear. -/
def GeneralPosition {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ a b c : Fin n, a ≠ b → b ≠ c → a ≠ c → ¬ Collinear ℝ {P a, P b, P c}

/-- `T` is a spanning tree: `n - 1` edges forming a connected graph on all the points. -/
def IsSpanningTree {n : ℕ} (T : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ T, ¬ e.IsDiag) ∧ T.card = n - 1 ∧
    (SimpleGraph.fromEdgeSet (T : Set (Sym2 (Fin n)))).Connected

/-- `T` is a minimum spanning tree. -/
def IsMST {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) (T : Finset (Sym2 (Fin n))) : Prop :=
  IsSpanningTree T ∧ ∀ T', IsSpanningTree T' → weight P T ≤ weight P T'

/-- Any two distinct edges of `E` meet only at a common endpoint. -/
def NonCrossing {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) (E : Finset (Sym2 (Fin n))) :
    Prop :=
  ∀ a b c d, s(a, b) ∈ E → s(c, d) ∈ E → s(a, b) ≠ s(c, d) →
    ∀ x ∈ segment ℝ (P a) (P b), x ∈ segment ℝ (P c) (P d) →
      ∃ v, (v = a ∨ v = b) ∧ (v = c ∨ v = d) ∧ x = P v

/-- `M` is a triangulation: a maximal non-crossing set of edges. -/
def IsTriangulation {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (M : Finset (Sym2 (Fin n))) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag) ∧ NonCrossing P M ∧
    ∀ e, ¬ e.IsDiag → e ∉ M → ¬ NonCrossing P (insert e M)

/-- `M` is a minimum weight triangulation. -/
def IsMWT {n : ℕ} (P : Fin n → EuclideanSpace ℝ (Fin 2)) (M : Finset (Sym2 (Fin n))) : Prop :=
  IsTriangulation P M ∧ ∀ M', IsTriangulation P M' → weight P M ≤ weight P M'

/-- The analogue of the Delaunay fact: some minimum spanning tree and some minimum weight
triangulation share `n - 1` edges. -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n → ∀ P : Fin n → EuclideanSpace ℝ (Fin 2), Function.Injective P →
      GeneralPosition P → ∃ T M, IsMST P T ∧ IsMWT P M ∧ (T ∩ M).card = n - 1 := by
  sorry

end OMA.S_mo_377703
