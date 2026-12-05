import Mathlib

/-!
# From planar graphs to tangent circles (the circle packing theorem)

Source: https://mathoverflow.net/questions/211782
Credit: @rynkatze (formalization written with Claude Code, model claude-opus-5-5)

The question (Morteza). For each planar graph with vertices `V_1, ..., V_n`, do there exist disjoint
circles `w_1, ..., w_n` in the plane such that `w_i` is tangent to `w_j` if and only if `V_i` is
adjacent to `V_j`? (For example, `K_4` is realized by four mutually tangent circles.) A comment
points to the Koebe-Andreev-Thurston circle packing theorem; every finite simple planar graph is
such a coin graph (Koebe 1936), so the answer is yes.

Conventions.
* Graphs are finite and simple, on a vertex type `V`.
* Mathlib has no notion of planarity, so we use Fáry's theorem: a finite simple graph is planar if and
  only if it has a straight-line plane drawing, i.e. an injective placement of the vertices in `ℝ²`
  such that no vertex lies on an edge it does not belong to, and two distinct edges meet only in a
  common endpoint.
* The circles are read as disks (centers `c v`, radii `r v > 0`) with pairwise disjoint interiors,
  `r u + r v ≤ dist (c u) (c v)` for `u ≠ v`; two of them are tangent when
  `dist (c u) (c v) = r u + r v`.
-/

namespace OMA.S_mo_211782

/-- A straight-line plane drawing of `G`: vertices at distinct points, no vertex in the interior of
an edge's segment, and two distinct edges meeting only at a common endpoint. -/
def IsStraightLineDrawing {V : Type*} (G : SimpleGraph V) (f : V → EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  Function.Injective f ∧
  (∀ a b v, G.Adj a b → v ≠ a → v ≠ b → f v ∉ segment ℝ (f a) (f b)) ∧
  (∀ a b c d, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    segment ℝ (f a) (f b) ∩ segment ℝ (f c) (f d) ⊆ f '' ({a, b} ∩ {c, d} : Set V))

/-- A finite graph is planar if it has a straight-line plane drawing (Fáry's theorem). -/
def IsPlanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → EuclideanSpace ℝ (Fin 2), IsStraightLineDrawing G f

/-- Every finite simple planar graph is a coin graph: there are disks with disjoint interiors, one
per vertex, two of them tangent exactly when the vertices are adjacent. -/
theorem main : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), IsPlanar G →
    ∃ (c : V → EuclideanSpace ℝ (Fin 2)) (r : V → ℝ), (∀ v, 0 < r v) ∧
      (∀ u v, u ≠ v → r u + r v ≤ dist (c u) (c v)) ∧
      (∀ u v, u ≠ v → (dist (c u) (c v) = r u + r v ↔ G.Adj u v)) := by
  sorry

end OMA.S_mo_211782
