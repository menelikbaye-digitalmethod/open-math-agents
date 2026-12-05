import Mathlib

/-!
# The vertex-count conjectures for the three-point ray drawing

Source: https://oeis.org/A338123 (Lars Blomberg, 2020).
Drawing convention and illustrations: https://oeis.org/A338122.
Credit: @hulkholden

For the conjectured range n >= 3, vertices include the bounding polygon in
the linked drawing: each ray that does not hit another starting point supplies
one boundary vertex. The enclosing circle is chosen beyond all finite ray
intersections, so those boundary vertices are distinct. Omitting them would
give 6 rather than the published 15 vertices for n = 3. The exceptional first
two terms use the unbounded drawing, giving the source's 3 and 4. Neither
conjecture below refers to these two exceptional terms.

The quadratic table is asserted on its literal stated range 3 <= n <= 800;
the recurrence is asserted for every n > 78. The geometric count is defined
independently of both conjectured formulas.
-/

namespace OMA.S_oeis_a338123

abbrev Point := ℝ × ℝ
abbrev Ray (n : ℕ) := Fin 3 × Fin n

noncomputable def unitVector (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

noncomputable def startPoint (i : Fin 3) : Point :=
  unitVector (2 * Real.pi * (i.val : ℝ) / 3)

noncomputable def direction (n : ℕ) (r : Ray n) : Point :=
  unitVector (2 * Real.pi * ((r.1.val : ℝ) / 3 + (r.2.val : ℝ) / (n : ℝ)))

noncomputable def rayPoint (n : ℕ) (r : Ray n) (t : ℝ) : Point :=
  startPoint r.1 + t • direction n r

def cross (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

-- A first hit is included; every point strictly beyond it is excluded.
def onStoppedRay (n : ℕ) (r : Ray n) (t : ℝ) : Prop :=
  0 ≤ t ∧ ∀ (i : Fin 3) (u : ℝ), i ≠ r.1 → 0 < u → u < t →
    rayPoint n r u ≠ startPoint i

noncomputable def determinant (n : ℕ) (r s : Ray n) : ℝ :=
  cross (direction n r) (direction n s)

noncomputable def crossingParameter (n : ℕ) (r s : Ray n) : ℝ :=
  cross (startPoint s.1 - startPoint r.1) (direction n s) / determinant n r s

def isCrossing (n : ℕ) (r s : Ray n) : Prop :=
  determinant n r s ≠ 0 ∧
    onStoppedRay n r (crossingParameter n r s) ∧
    onStoppedRay n s (crossingParameter n s r)

-- Collinear overlaps introduce no vertices except endpoints already counted.
-- Finset.image counts a multiple crossing only once.
noncomputable def finiteVertices (n : ℕ) : Finset Point := by
  classical
  exact (Finset.univ.image startPoint) ∪
    (((Finset.univ : Finset (Ray n × Ray n)).filter fun p =>
      isCrossing n p.1 p.2).image fun p =>
        rayPoint n p.1 (crossingParameter n p.1 p.2))

def escapes (n : ℕ) (r : Ray n) : Prop :=
  ∀ (i : Fin 3) (t : ℝ), i ≠ r.1 → 0 < t → rayPoint n r t ≠ startPoint i

noncomputable def boundaryVertices (n : ℕ) : Finset (Ray n) := by
  classical
  exact Finset.univ.filter (escapes n)

noncomputable def a (n : ℕ) : ℕ :=
  (finiteVertices n).card + if 3 ≤ n then (boundaryVertices n).card else 0

structure QuadraticRow where
  modulus : ℕ
  residues : List ℕ
  linear : ℤ
  constant : ℤ

-- Every row has leading coefficient 3 and denominator 4.
def quadraticRows : List QuadraticRow :=
  [⟨6, [5], 10, 7⟩,
   ⟨12, [1], 10, 11⟩,
   ⟨12, [2, 10], 0, 28⟩,
   ⟨12, [3], 4, 21⟩,
   ⟨12, [6], -10, 76⟩,
   ⟨12, [7], 10, 35⟩,
   ⟨12, [9], 4, 33⟩,
   ⟨24, [4, 20], -12, 76⟩,
   ⟨24, [8, 16], -12, 124⟩,
   ⟨120, [0], -40, -20⟩,
   ⟨120, [12, 36, 84, 108], -40, 316⟩,
   ⟨120, [24, 48, 72, 96], -40, 364⟩,
   ⟨120, [60], -40, -68⟩]

def quadraticTableHolds (n : ℕ) : Prop :=
  ∀ row ∈ quadraticRows, n % row.modulus ∈ row.residues →
    4 * (a n : ℤ) = 3 * (n : ℤ) ^ 2 + row.linear * (n : ℤ) + row.constant

theorem main :
    (∀ n : ℕ, 78 < n →
      (a n : ℤ) = 2160 - (a (n - 4) : ℤ) + (a (n - 12) : ℤ) +
        (a (n - 16) : ℤ) + (a (n - 60) : ℤ) + (a (n - 64) : ℤ) -
        (a (n - 72) : ℤ) - (a (n - 76) : ℤ)) ∧
    (∀ n : ℕ, 3 ≤ n → n ≤ 800 → quadraticTableHolds n) := by
  sorry

end OMA.S_oeis_a338123
