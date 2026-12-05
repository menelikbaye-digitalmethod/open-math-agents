import Mathlib

/-!
# A359061: k-gons formed by compass circles on the vertices of a regular n-gon.

Source: https://oeis.org/A359061
Credit: @journeyseeker29-dotcom

The entry is an irregular table T(n,k), n >= 2, k >= 2, counting the k-gons
among all circles constructed on the vertices of a regular n-gon using only a
compass. The construction is given in the companion entry A331702: a circle is
defined by a pair of distinct vertices, the first as centre and the distance
between them as radius. (This is not the diameter construction of A359009,
which the comments explicitly contrast.)

A k-gon is a bounded connected component of the complement of the union of
these circles whose frontier contains exactly k edges of the arrangement.
Edges are the connected components of a circle with the arrangement vertices
(points lying on at least two distinct circles) removed. The count of regions
in A359046 is F = E - V + 1, so only bounded regions are counted; we adopt
the same convention.

Conjecture: the only n >= 2 that produces any 2-gons is n = 2.
-/

namespace OMA.S_oeis_a359061

/-- The `k`-th vertex of a regular `n`-gon on the unit circle. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / n)

/-- The vertex set of a regular `n`-gon. -/
def vertices (n : ℕ) : Set ℂ :=
  {z | ∃ k : ℕ, k < n ∧ z = vertex n k}

/-- The distinct circles with centre at one vertex and radius the distance to
another vertex, as in A331702. -/
def circles (n : ℕ) : Set (Set ℂ) :=
  {C | ∃ c p, c ∈ vertices n ∧ p ∈ vertices n ∧ c ≠ p ∧
      C = Metric.sphere c (dist c p)}

/-- The union of all such circles. -/
def figure (n : ℕ) : Set ℂ :=
  ⋃ C ∈ circles n, C

/-- Arrangement vertices: points that lie on at least two distinct circles. -/
def arrVertices (n : ℕ) : Set ℂ :=
  {z | ∃ C₁ C₂, C₁ ∈ circles n ∧ C₂ ∈ circles n ∧ C₁ ≠ C₂ ∧ z ∈ C₁ ∧ z ∈ C₂}

/-- An edge of the arrangement: a connected component of a circle minus the
arrangement vertices. -/
def IsEdge (n : ℕ) (e : Set ℂ) : Prop :=
  ∃ C, C ∈ circles n ∧ ∃ z, z ∈ C \ arrVertices n ∧
    e = connectedComponentIn (C \ arrVertices n) z

/-- A region of the arrangement: a connected component of the complement of the
figure. -/
def IsRegion (n : ℕ) (R : Set ℂ) : Prop :=
  ∃ z, z ∉ figure n ∧ R = connectedComponentIn (figure n)ᶜ z

/-- The edges lying on the frontier of a region. -/
def sides (n : ℕ) (R : Set ℂ) : Set (Set ℂ) :=
  {e | IsEdge n e ∧ e ⊆ frontier R}

/-- A bounded k-gon in the arrangement for a regular `n`-gon. -/
def IsBoundedKGon (n k : ℕ) (R : Set ℂ) : Prop :=
  IsRegion n R ∧ Bornology.IsBounded R ∧ (sides n R).encard = k

/-- The recorded conjecture: among n >= 2, only n = 2 produces any 2-gons. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → ((∃ R : Set ℂ, IsBoundedKGon n 2 R) ↔ n = 2) := by
  sorry

end OMA.S_oeis_a359061
