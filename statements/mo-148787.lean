import Mathlib

/-!
# Realization spaces of polyhedra with prescribed face areas

Source: https://mathoverflow.net/questions/148787

Klyachko asks whether the realization space of a convex three-dimensional
polytope is contractible with the combinatorics and each facet area fixed.
We label the vertices and keep the exposed-face vertex sets of a reference
realization. Pairwise distances give coordinates for the realizations modulo
Euclidean isometries, including reflections. Equality of two-dimensional
Hausdorff measures on corresponding facets expresses equality of their areas.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_148787

abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- The vertices attaining the maximum of some linear functional. -/
def IsExposedFace {n : ℕ} (v : Fin n → Space) (I : Set (Fin n)) : Prop :=
  ∃ (l : Space →ₗ[ℝ] ℝ) (c : ℝ),
    (∀ i, l (v i) ≤ c) ∧ I = {i | l (v i) = c}

/-- A full-dimensional convex polytope specified by its labelled vertices. -/
def IsVertexRealization {n : ℕ} (v : Fin n → Space) : Prop :=
  (affineSpan ℝ (Set.range v)).direction = ⊤ ∧
    ∀ i : Fin n, IsExposedFace v {i}

/-- The polygon, edge or point spanned by the vertices with labels in `I`. -/
def faceHull {n : ℕ} (v : Fin n → Space) (I : Set (Fin n)) : Set Space :=
  convexHull ℝ (v '' I)

/-- All congruence classes with the same labelled faces and corresponding areas. -/
def realizations {n : ℕ} (v : Fin n → Space) : Set (Fin n → Fin n → ℝ) :=
  (fun w : Fin n → Space => fun i j => dist (w i) (w j)) ''
    {w | IsVertexRealization w ∧
      (∀ I, IsExposedFace w I ↔ IsExposedFace v I) ∧
      ∀ I, IsExposedFace v I →
        Module.finrank ℝ (affineSpan ℝ (v '' I)).direction = 2 →
        MeasureTheory.Measure.hausdorffMeasure 2 (faceHull w I) =
          MeasureTheory.Measure.hausdorffMeasure 2 (faceHull v I)}

theorem main :
    ∀ (n : ℕ) (v : Fin n → Space), IsVertexRealization v →
      ContractibleSpace (realizations v) := by
  sorry

end OMA.S_mo_148787
