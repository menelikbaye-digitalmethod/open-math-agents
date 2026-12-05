import Mathlib

/-!
# Does the caliper diameter formula hold for concave polyhedra?

Source: https://mathoverflow.net/questions/306404

MathOverflow #306404 asks whether the convex-polyhedron formula for the average caliper diameter
(mean width) across all 3D rotations,
  `∑_{e ∈ E} L_e * (π - δ_e) / (4 * π)`
(where `L_e` is the length of edge `e` and `δ_e` is the interior dihedral angle at `e`),
still holds for concave (non-convex) polyhedra, and asks for a counterexample if not.

The answer is No: the formula fails for non-convex polyhedra (for instance, an L-shaped prism
`([0, 2] × [0, 2] \ (1, 2] × (1, 2]) × [0, 1]`, whose edge-dihedral sum equals `5 / 2` while its
mean width is strictly smaller than `5 / 2`).
-/

namespace OMA.S_mo_306404

/-- Euclidean inner product on `ℝ³`. -/
noncomputable def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `ℝ³`. -/
noncomputable def normSq3 (u : Fin 3 → ℝ) : ℝ :=
  dot3 u u

/-- Caliper diameter (width) of a set `K ⊆ ℝ³` along direction `u`. -/
noncomputable def caliperWidth (K : Set (Fin 3 → ℝ)) (u : Fin 3 → ℝ) : ℝ :=
  sSup { dot3 u x | x ∈ K } - sInf { dot3 u x | x ∈ K }

/-- Average caliper diameter (mean width) of `K ⊆ ℝ³` uniformly averaged over all unit
directions on `S²`. -/
noncomputable def avgCaliperDiameter (K : Set (Fin 3 → ℝ)) : ℝ :=
  (1 / (4 * Real.pi)) *
    ∫ θ in (0 : ℝ)..Real.pi,
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        caliperWidth K ![Real.cos φ * Real.sin θ, Real.sin φ * Real.sin θ, Real.cos θ] *
          Real.sin θ

/-- A flat bounded face of a 3D polyhedron together with its outward unit normal. -/
structure FaceData where
  pts : Set (Fin 3 → ℝ)
  outNormal : Fin 3 → ℝ
  planeConst : ℝ

/-- An edge between two faces `f1` and `f2`, with endpoints `p0`, `p1` and inward unit face
directions `v1`, `v2` perpendicular to the edge inside `f1` and `f2`. -/
structure EdgeData (numFaces : ℕ) where
  p0 : Fin 3 → ℝ
  p1 : Fin 3 → ℝ
  f1 : Fin numFaces
  f2 : Fin numFaces
  v1 : Fin 3 → ℝ
  v2 : Fin 3 → ℝ

/-- A solid polyhedron in `ℝ³` with planar boundary faces, edges, and geometrically determined
interior dihedral angles. -/
structure Polyhedron3D where
  solid : Set (Fin 3 → ℝ)
  h_compact : IsCompact solid
  h_regular : solid = closure (interior solid)
  h_int_nonempty : (interior solid).Nonempty
  h_connected : IsConnected solid
  numFaces : ℕ
  faces : Fin numFaces → FaceData
  h_normal_unit : ∀ i, normSq3 (faces i).outNormal = 1
  h_on_plane : ∀ i, ∀ x ∈ (faces i).pts, dot3 (faces i).outNormal x = (faces i).planeConst
  h_frontier : frontier solid = ⋃ i, (faces i).pts
  h_side : ∀ i, ∀ x ∈ (faces i).pts, (∀ j ≠ i, x ∉ (faces j).pts) →
    ∃ r > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) r,
      x - ε • (faces i).outNormal ∈ solid ∧ x + ε • (faces i).outNormal ∉ solid
  numEdges : ℕ
  edges : Fin numEdges → EdgeData numFaces
  h_edge_ne : ∀ k, (edges k).p0 ≠ (edges k).p1
  h_edge_faces_ne : ∀ k, (edges k).f1 ≠ (edges k).f2
  h_edge_on_faces : ∀ k,
    segment ℝ (edges k).p0 (edges k).p1 ⊆
      (faces (edges k).f1).pts ∩ (faces (edges k).f2).pts
  h_edge_disjoint_open : ∀ k₁ k₂, k₁ ≠ k₂ →
    Disjoint (openSegment ℝ (edges k₁).p0 (edges k₁).p1)
      (openSegment ℝ (edges k₂).p0 (edges k₂).p1)
  h_face_inter_covered : ∀ i j, i ≠ j → ∃ V : Finset (Fin 3 → ℝ),
    ((faces i).pts ∩ (faces j).pts) \
      (⋃ k ∈ { k : Fin numEdges |
          ((edges k).f1 = i ∧ (edges k).f2 = j) ∨
          ((edges k).f1 = j ∧ (edges k).f2 = i) },
        segment ℝ (edges k).p0 (edges k).p1) ⊆ (V : Set (Fin 3 → ℝ))
  h_v1_unit : ∀ k, normSq3 (edges k).v1 = 1
  h_v2_unit : ∀ k, normSq3 (edges k).v2 = 1
  h_v1_perp_edge : ∀ k, dot3 (edges k).v1 ((edges k).p1 - (edges k).p0) = 0
  h_v2_perp_edge : ∀ k, dot3 (edges k).v2 ((edges k).p1 - (edges k).p0) = 0
  h_v1_perp_normal : ∀ k, dot3 (edges k).v1 (faces (edges k).f1).outNormal = 0
  h_v2_perp_normal : ∀ k, dot3 (edges k).v2 (faces (edges k).f2).outNormal = 0
  h_v1_inward : ∀ k, ∃ r > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) r,
    ((1 / 2 : ℝ) • ((edges k).p0 + (edges k).p1)) + ε • (edges k).v1 ∈
      (faces (edges k).f1).pts
  h_v2_inward : ∀ k, ∃ r > 0, ∀ ε ∈ Set.Ioo (0 : ℝ) r,
    ((1 / 2 : ℝ) • ((edges k).p0 + (edges k).p1)) + ε • (edges k).v2 ∈
      (faces (edges k).f2).pts

/-- Edge length `L_e`. -/
noncomputable def Polyhedron3D.edgeLen (P : Polyhedron3D) (k : Fin P.numEdges) : ℝ :=
  Real.sqrt (normSq3 ((P.edges k).p1 - (P.edges k).p0))

/-- Interior dihedral angle `δ_e ∈ (0, 2π)` at edge `e`. -/
noncomputable def Polyhedron3D.dihedral (P : Polyhedron3D) (k : Fin P.numEdges) : ℝ :=
  if dot3 (P.edges k).v1 (P.faces (P.edges k).f2).outNormal ≤ 0 then
    Real.arccos (dot3 (P.edges k).v1 (P.edges k).v2)
  else
    2 * Real.pi - Real.arccos (dot3 (P.edges k).v1 (P.edges k).v2)

/-- The convex-polyhedron edge-dihedral formula `∑_{e ∈ E} L_e * (π - δ_e) / (4 * π)`. -/
noncomputable def Polyhedron3D.edgeFormula (P : Polyhedron3D) : ℝ :=
  (∑ k : Fin P.numEdges, P.edgeLen k * (Real.pi - P.dihedral k)) / (4 * Real.pi)

/-- **MathOverflow #306404**: The average caliper diameter formula
`∑_{e ∈ E} L_e * (π - δ_e) / (4 * π)` does not hold in general for concave (non-convex)
polyhedra. -/
theorem main :
    ∃ P : Polyhedron3D, ¬ Convex ℝ P.solid ∧ avgCaliperDiameter P.solid ≠ P.edgeFormula := by
  sorry

end OMA.S_mo_306404
