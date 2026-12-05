import Mathlib

/-!
# Line-cover numbers of the icosahedral and dodecahedral graphs

Source: https://mathoverflow.net/questions/302928
Credit: @saphitv

Wolff and Ravsky ask for the exact minimum number of lines covering a crossing-free
straight-line drawing of each graph in the plane. Ravsky's comment identifies the
intervals as known bounds from https://arxiv.org/abs/1709.06965. The question gives no
proposed exact values. `main` records the bounds, and `IsLeast` characterizes each
minimum by attainability and a lower bound on every drawing.
-/

namespace OMA.S_mo_302928

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The icosahedron has two poles and two cyclic rings of five vertices. Each pole
joins its own ring, and upper vertex `i` joins lower vertices `i` and `i - 1`. -/
def icosahedralGraph : SimpleGraph (Bool ⊕ (Bool × Fin 5)) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl pole, .inr (ring, _) => pole = ring
    | .inr (ring₁, i), .inr (ring₂, j) =>
        (ring₁ = ring₂ ∧ j = i + 1) ∨
          (ring₁ = false ∧ ring₂ = true ∧ (j = i ∨ j = i - 1))
    | _, _ => False

/-- The dodecahedron as the generalized Petersen graph `G(10, 2)`.
The first copy of `Fin 10` is the outer cycle, and the second forms two pentagons. -/
def dodecahedralGraph : SimpleGraph (Fin 10 ⊕ Fin 10) :=
  SimpleGraph.fromRel fun u v => match u, v with
    | .inl i, .inl j => j = i + 1
    | .inr i, .inr j => j = i + 2
    | .inl i, .inr j => i = j
    | .inr _, .inl _ => False

/-- A crossing-free drawing puts vertices at distinct points. Edge interiors avoid
all vertices and the interiors of every other edge. -/
def IsPlaneDrawing {V : Type} (G : SimpleGraph V) (pos : V → Plane) : Prop :=
  Function.Injective pos ∧
    (∀ u v, G.Adj u v → ∀ w, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
    ∀ u v x y, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
      Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos x) (pos y))

/-- The graph can be drawn with at most `k` lines. The two endpoints of each edge
must lie on a common line, which therefore contains its whole segment. -/
def HasLineCover {V : Type} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (pos : V → Plane) (lines : Finset (AffineSubspace ℝ Plane)),
    IsPlaneDrawing G pos ∧ lines.card ≤ k ∧
    (∀ L ∈ lines, ∃ a b : Plane, a ≠ b ∧ L = affineSpan ℝ ({a, b} : Set Plane)) ∧
    ∀ u v, G.Adj u v → ∃ L ∈ lines, pos u ∈ L ∧ pos v ∈ L

theorem main :
    (∃ i ∈ Set.Icc (13 : ℕ) 15, IsLeast {k | HasLineCover icosahedralGraph k} i) ∧
    (∃ d ∈ Set.Icc (9 : ℕ) 10, IsLeast {k | HasLineCover dodecahedralGraph k} d) := by
  sorry

end OMA.S_mo_302928
