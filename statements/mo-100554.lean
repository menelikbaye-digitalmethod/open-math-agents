import Mathlib

/-!
# Possible structures for minimal tiling sets

Source: https://mathoverflow.net/questions/100554, posed by Zomulgustar.
Credit: @mythintios

The source asks for the realizable finite edge families. The classification below uses an
explicit bounded-patch criterion. Its integer and rational code fixes triangulations, one
parameter box, and a radius excluding all maximal forbidden subfamilies. For every radius,
all desired edges must admit patches at a common parameter in that box.

We interpret polygonal tiles as filled simple polygons and distinct types as distinct up to
Euclidean isometry. Reflections are allowed, and contacts need not be edge to edge.
-/

namespace OMA.S_mo_100554

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def IsPolygon (P : Set Plane) : Prop :=
  IsCompact P ∧ (interior P).Nonempty ∧ closure (interior P) = P ∧
    ∃ (boundary : Metric.sphere (0 : Plane) 1 → Plane)
      (m : ℕ) (a b : Fin m → Plane),
      Continuous boundary ∧ Function.Injective boundary ∧
        Set.range boundary = frontier P ∧ frontier P = ⋃ i, segment ℝ (a i) (b i)

def PolygonCongruent (P Q : Set Plane) : Prop :=
  ∃ motion : Plane ≃ᵢ Plane, motion '' P = Q

def Tiles {n : ℕ} (P : Fin n → Set Plane) (S : Finset (Fin n)) : Prop :=
  ∃ T : Set (Set Plane),
    (⋃ Q ∈ T, Q) = Set.univ ∧
      T.Pairwise (fun Q R => Disjoint (interior Q) (interior R)) ∧
      ∀ Q ∈ T, ∃ i ∈ S, PolygonCongruent (P i) Q

def IsMinimalTilingSet {n : ℕ} (P : Fin n → Set Plane) (S : Finset (Fin n)) : Prop :=
  Tiles P S ∧ ∀ U, U ⊆ S → U ≠ S → ¬ Tiles P U

/-- Only hyperedges contained wholly in the chosen vertices appear in the induced family. -/
def IsRealizable {n : ℕ} (edges : Finset (Finset (Fin n))) : Prop :=
  ∃ P : Fin n → Set Plane,
    (∀ i, IsPolygon (P i)) ∧
      (∀ i j, i ≠ j → ¬ PolygonCongruent (P i) (P j)) ∧
      ∀ S, S ∈ edges ↔ IsMinimalTilingSet P S

def IsClutter {n : ℕ} (edges : Finset (Finset (Fin n))) : Prop :=
  ∅ ∉ edges ∧ ∀ S ∈ edges, ∀ U ∈ edges, S ⊆ U → S = U

def IsForbidden {n : ℕ} (edges : Finset (Finset (Fin n))) (S : Finset (Fin n)) : Prop :=
  ¬ ∃ E ∈ edges, E ⊆ S

def IsMaximalForbidden {n : ℕ} (edges : Finset (Finset (Fin n)))
    (S : Finset (Fin n)) : Prop :=
  IsForbidden edges S ∧ ∀ U, S ⊆ U → IsForbidden edges U → U = S

abbrev Coordinates := Fin 2 → ℝ

structure Mesh where
  vertexCount : ℕ
  faces : Finset (Finset (Fin vertexCount))

/-- Explicit barycentric membership, including the empty face. -/
def FaceHull {m : ℕ} (p : Fin m → Coordinates) (face : Finset (Fin m)) : Set Coordinates :=
  {x | ∃ t : Fin m → ℝ,
    (∀ i, 0 ≤ t i) ∧ (∀ i, i ∉ face → t i = 0) ∧ (∑ i, t i) = 1 ∧
      ∀ k, x k = ∑ i, t i * p i k}

def doubledSignedArea (a b c : Coordinates) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

def MeshRegion (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates) : Set Coordinates :=
  ⋃ face ∈ mesh.faces, FaceHull p face

def MeshEmbedding (mesh : Mesh) (p : Fin mesh.vertexCount → Coordinates) : Prop :=
  Function.Injective p ∧
    (∀ face ∈ mesh.faces, ∃ i j k, face = {i, j, k} ∧ doubledSignedArea (p i) (p j) (p k) ≠ 0) ∧
    ∀ face ∈ mesh.faces, ∀ other ∈ mesh.faces,
      FaceHull p face ∩ FaceHull p other = FaceHull p (face ∩ other)

/-- Points on a parabola give a rational convex reference polygon in boundary order. -/
def ReferencePoints (m : ℕ) (i : Fin m) (k : Fin 2) : ℝ :=
  if k = 0 then i.val else (i.val : ℝ) ^ 2

def IsReferenceTriangulation (mesh : Mesh) : Prop :=
  3 ≤ mesh.vertexCount ∧ MeshEmbedding mesh (ReferencePoints mesh.vertexCount) ∧
    MeshRegion mesh (ReferencePoints mesh.vertexCount) =
      FaceHull (ReferencePoints mesh.vertexCount) Finset.univ

/-- Orthogonal matrices include both possible orientations. -/
def IsOrthogonalMatrix (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j, (∑ k, A k i * A k j) = if i = j then 1 else 0

def AffineCopy (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates)
    (P : Set Coordinates) : Set Coordinates :=
  (fun x k => (∑ j, A k j * x j) + t k) '' P

def AffineCongruent (P Q : Set Coordinates) : Prop :=
  ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (t : Coordinates),
    IsOrthogonalMatrix A ∧ AffineCopy A t P = Q

def SquaredDistance (x y : Coordinates) : ℝ := ∑ k, (x k - y k) ^ 2

/-- Coordinate form of interior membership using only ordered-field operations. -/
def CoordinateInterior (P : Set Coordinates) : Set Coordinates :=
  {x | ∃ ε : ℝ, 0 < ε ∧ ∀ y, SquaredDistance x y < ε ^ 2 → y ∈ P}

structure PatchCode (n : ℕ) where
  mesh : Fin n → Mesh
  lo : (v : Fin n) → Fin (mesh v).vertexCount → Fin 2 → ℚ
  hi : (v : Fin n) → Fin (mesh v).vertexCount → Fin 2 → ℚ
  radiusBound : ℕ
  minArea : ℚ
  forbiddenRadius : ℕ

abbrev Parameters {n : ℕ} (code : PatchCode n) :=
  (v : Fin n) → Fin (code.mesh v).vertexCount → Coordinates

def InBox {n : ℕ} (code : PatchCode n) (p : Parameters code) : Prop :=
  ∀ v i k, (code.lo v i k : ℝ) ≤ p v i k ∧ p v i k ≤ (code.hi v i k : ℝ)

def GoodCode {n : ℕ} (code : PatchCode n) : Prop :=
  0 < code.radiusBound ∧ 0 < code.minArea ∧ 0 < code.forbiddenRadius ∧
    (∀ v, IsReferenceTriangulation (code.mesh v)) ∧
    (∃ p, InBox code p) ∧
    ∀ p, InBox code p →
      (∀ v, MeshEmbedding (code.mesh v) (p v)) ∧
      (∀ v i, SquaredDistance (p v i) 0 ≤ (code.radiusBound : ℝ) ^ 2) ∧
      (∀ v, ∃ i j k, {i, j, k} ∈ (code.mesh v).faces ∧
        2 * (code.minArea : ℝ) ≤ |doubledSignedArea (p v i) (p v j) (p v k)|) ∧
      ∀ v w, v ≠ w → ¬ AffineCongruent (MeshRegion (code.mesh v) (p v))
        (MeshRegion (code.mesh w) (p w))

/-- The positive area bound makes the disjunction over copy counts finite. -/
def HasPatch {n : ℕ} (code : PatchCode n) (p : Parameters code)
    (S : Finset (Fin n)) (r : ℕ) : Prop :=
  ∃ (m : ℕ) (kind : Fin m → Fin n) (A : Fin m → Matrix (Fin 2) (Fin 2) ℝ)
    (t : Fin m → Coordinates),
    let placed : Fin m → Set Coordinates := fun i =>
      AffineCopy (A i) (t i) (MeshRegion (code.mesh (kind i)) (p (kind i)))
    (m : ℝ) * (code.minArea : ℝ) ≤ 4 * ((r : ℝ) + 2 * (code.radiusBound : ℝ)) ^ 2 ∧
    (∀ i, kind i ∈ S ∧ IsOrthogonalMatrix (A i) ∧
      ∀ k, |t i k| ≤ (r : ℝ) + (code.radiusBound : ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (CoordinateInterior (placed i)) (CoordinateInterior (placed j))) ∧
    ∀ x : Coordinates, (∀ k, |x k| ≤ (r : ℝ)) → ∃ i, x ∈ placed i

def PassesFinitePatchCriterion {n : ℕ} (edges : Finset (Finset (Fin n))) : Prop :=
  IsClutter edges ∧ ∃ code : PatchCode n, GoodCode code ∧
    (∀ p, InBox code p → ∀ F, IsMaximalForbidden edges F →
      ¬ HasPatch code p F code.forbiddenRadius) ∧
    ∀ r : ℕ, 0 < r → ∃ p, InBox code p ∧ ∀ E ∈ edges, HasPatch code p E r

theorem main : ∀ (n : ℕ) (edges : Finset (Finset (Fin n))),
    IsRealizable edges ↔ PassesFinitePatchCriterion edges := by
  sorry

end OMA.S_mo_100554
