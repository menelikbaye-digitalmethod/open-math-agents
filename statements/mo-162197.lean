import Mathlib

/-!
# Boundary bases in pulling triangulations and the six-cube obstruction

Source: https://mathoverflow.net/questions/162197

The full-dimensional cells of a pulling stage are cones from a vertex over
simplices in supporting facets that avoid the vertex. Each full cell has a
codimension-one face in the boundary. The facet representation also gives
a direct construction of a full simplex through any given point. The stronger claim about
intersecting a polytope face of the same dimension as a lower simplex fails:
the triangle at prefix lengths zero, three and six in the staircase pulling
cell of the six-cube meets every two-dimensional cube face in at most a point.
-/

open Set
open scoped BigOperators

namespace OMA.S_mo_162197

abbrev Point (d : ℕ) := Fin d → ℝ

def hull {d : ℕ} (T : Finset (Point d)) : Set (Point d) := convexHull ℝ (T : Set (Point d))

def conedCell {d : ℕ} (V S : Finset (Point d)) : Prop :=
  ∃ (v : Point d) (B : Finset (Point d)) (ℓ : Point d →ₗ[ℝ] ℝ) (c : ℝ),
    v ∈ V ∧ B ⊆ V ∧ B.card = d ∧ AffineIndependent ℝ ((↑) : B → Point d) ∧
    S = insert v B ∧ (∀ u ∈ V, ℓ u ≤ c) ∧ (∀ u ∈ B, ℓ u = c) ∧ ℓ v < c

def hasBoundaryBase {d : ℕ} (V S : Finset (Point d)) : Prop :=
  S ⊆ V ∧ S.card = d + 1 ∧ AffineIndependent ℝ ((↑) : S → Point d) ∧
  ∃ B : Finset (Point d), B ⊆ S ∧ B.card = d ∧ hull B ⊆ frontier (hull V)

noncomputable def facetPoints {d : ℕ} (V : Finset (Point d)) (ℓ : Point d →ₗ[ℝ] ℝ) (c : ℝ) :
    Finset (Point d) := by
  classical
  exact V.filter (fun x => ℓ x = c)

def facetPresentation {d m : ℕ} (V : Finset (Point d))
    (ℓ : Fin m → Point d →ₗ[ℝ] ℝ) (c : Fin m → ℝ) : Prop :=
  (∀ x, x ∈ hull V ↔ ∀ i, ℓ i x ≤ c i) ∧
  ∀ i, Module.finrank ℝ (affineSpan ℝ (facetPoints V (ℓ i) (c i) : Set (Point d))).direction + 1 = d

def cubeVertex (n : ℕ) : Point 6 := fun i => if i.val < n then 1 else 0

def prefixSimplex : Set (Point 6) := Set.range (fun n : Fin 7 => cubeVertex n.val)

def middleTriangle : Fin 3 → Point 6 := ![cubeVertex 0, cubeVertex 3, cubeVertex 6]

def cubeFace (fixed : Finset (Fin 6)) (value : Fin 6 → Bool) : Set (Point 6) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i ∈ fixed, x i = if value i then 1 else 0}

def prefixFace (n : ℕ) : Set (Point 6) :=
  {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∀ i, i.val < n → x i = 1}

theorem main :
    (∀ (d : ℕ) (V : Finset (Point d)) (cells : Set (Finset (Point d))),
      (∀ S ∈ cells, conedCell V S) →
      (∀ p ∈ hull V, ∃ S ∈ cells, p ∈ hull S) →
      ∀ p ∈ hull V, ∃ S ∈ cells, p ∈ hull S ∧ hasBoundaryBase V S) ∧
    (∀ (d m : ℕ) (V : Finset (Point d)) (ℓ : Fin m → Point d →ₗ[ℝ] ℝ) (c : Fin m → ℝ),
      1 < V.card → facetPresentation V ℓ c →
      ∀ p ∈ hull V, ∃ S : Finset (Point d), p ∈ hull S ∧ hasBoundaryBase V S) ∧
    ((∀ n : Fin 7, cubeVertex n.val ∈ prefixFace n.val ∧
      ∀ x ∈ prefixFace n.val, ∀ i, cubeVertex n.val i ≤ x i) ∧
    (∀ i : Fin 6, prefixFace i.succ.val = prefixFace i.val ∩ {x | x i = 1} ∧
      cubeVertex i.val ∉ prefixFace i.succ.val) ∧
    (∀ n : Fin 7, Module.finrank ℝ (affineSpan ℝ (prefixFace n.val)).direction = 6 - n.val) ∧
    AffineIndependent ℝ (fun n : Fin 7 => cubeVertex n.val) ∧
    AffineIndependent ℝ middleTriangle ∧ Set.range middleTriangle ⊆ prefixSimplex ∧
    ∀ fixed : Finset (Fin 6), fixed.card = 4 → ∀ value : Fin 6 → Bool,
      (convexHull ℝ (Set.range middleTriangle) ∩ cubeFace fixed value).Subsingleton) := by
  sorry

end OMA.S_mo_162197
