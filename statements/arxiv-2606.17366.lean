import Mathlib

/-!
# Persistent homology does not determine polygonal knotting

Source: https://arxiv.org/abs/2606.17366, abstract and §2.2.1.
The paper takes the vertices of a piecewise-linear loop as a point cloud and
extracts cycle representatives from its degree-one Vietoris–Rips persistence
over `ℤ/2`. We answer the exact recognition question in the universal sense.

The witness consists of two embedded closed polygons with the same seven
distinct spatial vertices. Project along the third coordinate. No three
projected vertices are collinear. The first polygon has a crossing-free
diagram. The second has exactly three distinct crossing positions, with
nonzero height separation and alternating Gauss word `A B C A B C`. This
is the standard trefoil diagram (the absolute handedness is immaterial).
The projection tests use signed area determinants and sort crossings along
each edge by their exact rational parameters.

The degree-one Rips homology of their common cloud vanishes at every scale.
Every edge away from vertex zero belongs to a triangle through vertex zero
as soon as that edge is present. The theorem constructs a mod-two filling
for every cycle at every threshold. Thus both persistence diagrams, and
both hyperedge sets defined by Eq. (1) of the paper, are empty. The example
concerns exact recognition on individual loops; the paper reports
distributional differences across ensembles.
-/

namespace OMA.S_arxiv_2606_17366

abbrev Vertex := Fin 7
abbrev Point := Fin 3 → ℤ
abbrev Polygon := Equiv.Perm Vertex

def cloud : Vertex → Point :=
  ![![0, 0, 0], ![-8, 6, 6], ![10, 0, 7], ![-3, -7, 5],
    ![-10, -5, -6], ![-1, 8, -4], ![7, -3, -5]]

def det (p q : Point) : ℤ := p 0 * q 1 - p 1 * q 0

def squaredDistance (u v : Vertex) : ℤ :=
  (cloud u 0 - cloud v 0)^2 + (cloud u 1 - cloud v 1)^2 +
    (cloud u 2 - cloud v 2)^2

def projectedGeneralPosition : Prop :=
  ∀ i j k : Vertex, i < j → j < k →
    det (cloud j - cloud i) (cloud k - cloud i) ≠ 0

/-- An intersection of the interiors of the two projected edges. The
positive denominator is common to both edge parameters and the height gap. -/
structure Crossing where
  first : Vertex
  second : Vertex
  denominator : ℤ
  firstParameter : ℤ
  secondParameter : ℤ
  heightGap : ℤ
  deriving DecidableEq

def crossing (p : Polygon) (i j : Vertex) : Option Crossing :=
  let p₁ := cloud (p i)
  let p₂ := cloud (p (i + 1))
  let q₁ := cloud (p j)
  let q₂ := cloud (p (j + 1))
  let a := p₂ - p₁
  let b := q₂ - q₁
  let c := q₁ - p₁
  let determinant := det a b
  let sign : ℤ := if determinant < 0 then -1 else 1
  let d := sign * determinant
  let s := sign * det c b
  let t := sign * det c a
  if 0 < s ∧ s < d ∧ 0 < t ∧ t < d then
    some ⟨i, j, d, s, t, (p₁ 2 - q₁ 2) * d + s * a 2 - t * b 2⟩
  else none

def diagram (p : Polygon) : List Crossing :=
  (List.finRange 7).flatMap fun i =>
    (List.finRange 7).filterMap fun j =>
      if i < j ∧ i + 1 ≠ j ∧ j + 1 ≠ i then crossing p i j else none

structure Visit where
  edge : Vertex
  numerator : ℤ
  denominator : ℤ
  label : ℕ
  isOver : Bool
  deriving DecidableEq

def visits (p : Polygon) : List Visit :=
  ((diagram p).zipIdx.flatMap fun (c, label) =>
    [⟨c.first, c.firstParameter, c.denominator, label, decide (0 < c.heightGap)⟩,
     ⟨c.second, c.secondParameter, c.denominator, label, decide (c.heightGap < 0)⟩]
  ).mergeSort fun a b =>
    decide (a.edge < b.edge ∨ a.edge = b.edge ∧
      a.numerator * b.denominator ≤ b.numerator * a.denominator)

def gaussWord (p : Polygon) : List (ℕ × Bool) :=
  (visits p).map fun v => (v.label, v.isOver)

def regularDiagram (p : Polygon) : Prop :=
  (∀ c ∈ diagram p, c.heightGap ≠ 0) ∧
  (visits p).Pairwise fun a b =>
    a.edge ≠ b.edge ∨ a.numerator * b.denominator ≠ b.numerator * a.denominator

/-- Unoriented edge coefficients in the Rips complex at squared scale `s`. -/
structure Cycle (s : ℝ) where
  coeff : Vertex → Vertex → ZMod 2
  symm : ∀ u v, coeff u v = coeff v u
  diagonal : ∀ u, coeff u u = 0
  supported : ∀ u v, s < (squaredDistance u v : ℝ) → coeff u v = 0
  closed : ∀ u, ∑ v, coeff u v = 0

/-- A 2-chain on triangles `{0,u,v}` of the Rips complex. The two symmetric
entries for `u,v` denote the same unoriented triangle coefficient. -/
structure ConeChain (s : ℝ) where
  coeff : Vertex → Vertex → ZMod 2
  symm : ∀ u v, coeff u v = coeff v u
  diagonal : ∀ u, coeff u u = 0
  apex : ∀ u, coeff 0 u = 0
  supported : ∀ u v, coeff u v ≠ 0 →
    (squaredDistance u v : ℝ) ≤ s ∧
      (squaredDistance 0 u : ℝ) ≤ s ∧ (squaredDistance 0 v : ℝ) ≤ s

def ConeChain.boundary {s : ℝ} (f : ConeChain s) (u v : Vertex) : ZMod 2 :=
  if u = v then 0
  else if u = 0 then ∑ k, f.coeff v k
  else if v = 0 then ∑ k, f.coeff u k
  else f.coeff u v

theorem main :
    Function.Injective cloud ∧ projectedGeneralPosition ∧
    (∃ unknotted trefoil : Polygon,
      Set.range (cloud ∘ unknotted) = Set.range (cloud ∘ trefoil) ∧
      diagram unknotted = [] ∧ regularDiagram trefoil ∧
      gaussWord trefoil = [(0, true), (1, false), (2, true),
        (0, false), (1, true), (2, false)]) ∧
    ∀ (s : ℝ) (c : Cycle s), ∃ f : ConeChain s, ∀ u v, f.boundary u v = c.coeff u v := by sorry

end OMA.S_arxiv_2606_17366
