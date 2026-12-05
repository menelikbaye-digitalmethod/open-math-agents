import Mathlib

namespace OMA.S_mo_314154

abbrev Plane := EuclideanSpace ℝ (Fin 2)

def AngleEq (P Q R : Plane) (value : ℝ) : Prop :=
  P ≠ Q ∧ R ≠ Q ∧ EuclideanGeometry.angle P Q R = value

def line (P Q : Plane) : Set Plane :=
  ↑(affineSpan ℝ ({P, Q} : Set Plane))

def perspector (A B C A₁ B₁ C₁ P : Plane) : Prop :=
  Collinear ℝ ({A, A₁, P} : Set Plane) ∧
  Collinear ℝ ({B, B₁, P} : Set Plane) ∧
  Collinear ℝ ({C, C₁, P} : Set Plane)

noncomputable def weight (side x y : ℝ) : ℝ :=
  side / (Real.sin ((2 * x + y) / 3) * Real.sin ((x + 2 * y) / 3))

noncomputable def barycentricPoint (A B C : Plane) (x y z : ℝ) : Plane :=
  (x / (x + y + z)) • A + (y / (x + y + z)) • B + (z / (x + y + z)) • C

/--
Source: https://mathoverflow.net/questions/314154, asked by Đào Thanh Oai.

The common point of AA₁, BB₁ and CC₁ in item 2 has homogeneous barycentric
coordinates in the order A, B, C given by the side length opposite each vertex
times the product of cosecants at (2u + v)/3 and (u + 2v)/3, where u and v
are the angles at the other two vertices. The self-answer
https://mathoverflow.net/a/364885 cites Floor van Lamoen's Equilateral Chordal
Triangles, which gives the trilinears for this family on p. 36. Multiplication by the corresponding opposite side
length converts each trilinear coordinate to a barycentric coordinate.

The opening sentence describes a noncollinear triangle ABC in the Euclidean
plane with the usual interior angles α, β, γ in radians. The points chosen
on its sides belong to the closed segments. The five displayed angles are
ordinary unoriented angles with both rays defined, as expressed by AngleEq.
Item 2 uses full lines in its three intersections. Its description of
A₁B₁C₁ as an equilateral triangle requires noncollinear vertices. The diagram
pairs A with A₁, B with B₁ and C with C₁. The perspector in item 2 lies on
the three joining lines, each defined by distinct corresponding vertices.
Concurrency is expressed by collinearity with each corresponding pair.
The homogeneous weights are positive for a noncollinear triangle and are
divided by their sum.

Not stated here: concyclicity and the sixth angle in item 1, equilaterality
in item 2, and homothety in item 3. The final question asks for the
coordinates of the perspector.

Numerical controls: sampled D on AB in six reference triangles, including
equilateral, right, acute scalene and obtuse scalene cases, then intersected
the five successive rays with the prescribed sides. In the 328 admissible
samples, checked all five angles and compared the normalized barycentric
point with the intersection of two distinct joining lines and with each
joining line determined by a distinct pair. The largest position or
line-distance error was below 1.1 × 10⁻¹⁴. Two of those samples had
D = I = B and B₁ = B and are excluded by the joining-line hypothesis.
A separate check reproduced both the centroid collapse in the unit
equilateral case at D = A + (2/3) • (B - A) and B₁ = B in the unit right
case at D = B, with the five angles holding to within 10⁻¹². Nearby
nondegenerate cases passed the same angle and perspector comparisons
to within 10⁻¹².
-/
theorem main :
    ∀ (A B C D E F G H I A₁ B₁ C₁ : Plane),
    ¬ Collinear ℝ ({A, B, C} : Set Plane) →
    D ∈ segment ℝ A B → G ∈ segment ℝ A B →
    I ∈ segment ℝ B C → F ∈ segment ℝ B C →
    E ∈ segment ℝ C A → H ∈ segment ℝ C A →
    (let α := EuclideanGeometry.angle B A C
      let β := EuclideanGeometry.angle C B A
      let γ := EuclideanGeometry.angle A C B
      AngleEq E D A (2 * β / 3 + γ / 3) ∧
      AngleEq F E C (α / 3 + 2 * β / 3) ∧
      AngleEq G F B (α / 3 + 2 * γ / 3) ∧
      AngleEq H G A (β / 3 + 2 * γ / 3) ∧
      AngleEq I H C (2 * α / 3 + β / 3)) →
    line H I ∩ line F G = {A₁} →
    line D E ∩ line H I = {B₁} →
    line F G ∩ line D E = {C₁} →
    ¬ Collinear ℝ ({A₁, B₁, C₁} : Set Plane) →
    A ≠ A₁ → B ≠ B₁ → C ≠ C₁ →
    let α := EuclideanGeometry.angle B A C
    let β := EuclideanGeometry.angle C B A
    let γ := EuclideanGeometry.angle A C B
    let x := weight (dist B C) β γ
    let y := weight (dist C A) α γ
    let z := weight (dist A B) α β
    {P : Plane | perspector A B C A₁ B₁ C₁ P} = {barycentricPoint A B C x y z} := by
  sorry

end OMA.S_mo_314154
