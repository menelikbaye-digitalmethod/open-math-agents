import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4
import Mathlib

/-!
# Finite triangulation and the classification of triangulated surfaces

The barycentric carrier is the union of the closed three-vertex faces in the standard simplex.
The first input is the surface triangulation theorem. The second converts a triangulated surface
to one of the canonical polygon quotients. Their interfaces express the data of
ClassificationOfSurfaces' geometric realization in Mathlib types.
-/

open Set Topology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1

/-- Every compact Eval surface has a finite geometric triangulation. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset (Finset V)),
      (∀ t ∈ F, t.card = 3) ∧
      Nonempty ({x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} ≃ₜ M)

/-- Every triangulated compact Eval surface has one of the canonical polygon models. -/
def H2 : Prop :=
  let D := Metric.closedBall (0 : ℂ) 1
  let z (t : ℝ) : D := ⟨Real.fourierChar t, (Real.fourierChar t).2.le⟩
  let R (o : Bool) (p n : ℕ) (u v : D) :=
    let d : ℝ := (if o then 4 else 2) * p + 3 * n
    let edge (s t : ℝ) := u = z (s / d) ∧ v = z (t / d)
    (∃ (i : Fin p) (x : Icc (0 : ℝ) 1), if o then
        edge (4 * i + x) (4 * i + 3 - x) ∨ edge (4 * i + 1 + x) (4 * i + 4 - x)
      else edge (2 * i + x) (2 * i + 1 + x)) ∨
      ∃ (i : Fin n) (x : Icc (0 : ℝ) 1), edge (-(3 * i + x)) (-(3 * i + 3 - x))
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (modelWithCornersEuclideanHalfSpace 2) 0 M],
    ∀ (V : Type) [Fintype V] [DecidableEq V] (F : Finset (Finset V)),
    (∀ t ∈ F, t.card = 3) →
    Nonempty ({x : V → ℝ | x ∈ stdSimplex ℝ V ∧ ∃ t ∈ F, ∀ v ∉ t, x v = 0} ≃ₜ M) →
    Nonempty (M ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∨
    ∃ (o : Bool) (p n : ℕ), (1 ≤ p ∨ o = true ∧ 1 ≤ n) ∧ Nonempty (M ≃ₜ Quot (R o p n))

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4.H1 := by
  intro triangulate classify M _ _ _ _ _ _
  obtain ⟨V, finite, dec, F, cards, homeo⟩ := triangulate M
  exact @classify M _ _ _ _ _ _ V finite dec F cards homeo

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_two_R1_H4_R4_H1_R1
