import Mathlib

open Filter
open scoped Topology

namespace OMA.S_mo_314983

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The interior of the segment joining the endpoints of an unordered edge. -/
def edgeInterior {n : ℕ} (p : Fin n → Plane) : Sym2 (Fin n) → Set Plane :=
  Sym2.lift ⟨fun u v => openSegment ℝ (p u) (p v),
    fun u v => openSegment_symm ℝ (p u) (p v)⟩

/-- Vertices lie at distinct points and off the interiors of all edges. Each
edge interior meets the interior of at most one other edge. -/
def IsOnePlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → Plane) : Prop :=
  Function.Injective p ∧
    ∀ e ∈ G.edgeSet,
      Disjoint (edgeInterior p e) (Set.range p) ∧
        {f ∈ G.edgeSet | f ≠ e ∧ (edgeInterior p e ∩ edgeInterior p f).Nonempty}.ncard ≤ 1

/-- MathOverflow 314983. Is there a family of subquadratic-size universal
point sets for straight-line drawings of 1-plane graphs? -/
theorem main :
    ∃ U : ℕ → Finset Plane,
      Tendsto (fun n : ℕ => ((U n).card : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0) ∧
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
        (∃ p : Fin n → Plane, IsOnePlaneDrawing G p) →
        ∃ q : Fin n → Plane, IsOnePlaneDrawing G q ∧ ∀ v, q v ∈ U n := by
  sorry

end OMA.S_mo_314983
