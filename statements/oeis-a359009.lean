import Mathlib

/-!
# A359009: k-gons in the arrangement of diameter circles of a regular n-gon

Source: https://oeis.org/A359009

The entry: irregular table read by rows, `T(n,k)` is the number of `k`-gons formed,
`k >= 2`, when every pair of `n` points, placed at the vertices of a regular `n`-gon, are
connected by a circle and where the points lie at the ends of the circle's diameter.
Offset: `n >= 2`.

Formalized conjectures (all four, as a conjunction):
1. for odd `n` all vertices are simple, other than those defining the diameters of the
   circles (the `n` polygon points): every other vertex lies on exactly two circles;
2. for `n > 2` and `(n - 2) mod 4 = 0`, `T(n,2) = n`;
3. for `n mod 4 = 0`, `T(n,2) = k*n` for some `k >= 2`;
4. for odd `n`, `T(n,2) = 0`.

Conventions / reading choices:
* The plane is `ℂ`; the polygon points are `pt n j = exp(2πij/n)`, `j : Fin n`
  (position and size are irrelevant by similarity invariance).
* For `i ≠ j` the circle `circ n i j` is the circle with diameter from `pt n i` to `pt n j`
  (as a set; for even `n` all diametrically opposite pairs give the same circumcircle).
* Vertices of the arrangement: the `n` polygon points together with every point lying on
  two distinct circles (needed for `n = 2`, where the row is `1`: one circle with two
  marked points is a `2`-gon).
* Edges: connected components of (union of circles) minus vertices (open arcs).
* Faces: bounded connected components of the complement of the union of circles
  (the unbounded face is not counted).
* A face is a `k`-gon when exactly `k` edges lie in its frontier.
* `T n k : ℕ` is the number of `k`-gon faces (`Set.ncard`, all sets involved are finite).
* Index ranges: offset 2 honored, all statements require `2 ≤ n`; odd `n` therefore means
  `n >= 3`, and `n mod 4 = 0` means `n >= 4`.
* The definition was checked by hand against the listed terms: rows
  `n = 2: 1`, `n = 3: 0, 7`, `n = 4: 8, 4` (four outer lenses, four lenses at the centre
  and four triangles), and the row structure of later rows (e.g. `n = 5: 0, 40, 20, 6`,
  `n = 6: 6, 6, 72, 6, 0, ..., 0, 1` with a central `12`-gon).
-/

namespace OMA.S_oeis_a359009

open Complex

/-- The `j`-th vertex of the regular `n`-gon inscribed in the unit circle. -/
noncomputable def pt (n : ℕ) (j : Fin n) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((j : ℕ) : ℂ) / (n : ℂ))

/-- The circle having the segment from `pt n i` to `pt n j` as a diameter. -/
noncomputable def circ (n : ℕ) (i j : Fin n) : Set ℂ :=
  Metric.sphere ((pt n i + pt n j) / 2) (‖pt n i - pt n j‖ / 2)

/-- The union of all the circles. -/
noncomputable def curves (n : ℕ) : Set ℂ :=
  ⋃ (i : Fin n) (j : Fin n) (_ : i ≠ j), circ n i j

/-- Vertices: the polygon points and all points lying on two distinct circles. -/
noncomputable def verts (n : ℕ) : Set ℂ :=
  Set.range (pt n) ∪
    {z | ∃ i j k l : Fin n, i ≠ j ∧ k ≠ l ∧ circ n i j ≠ circ n k l ∧
      z ∈ circ n i j ∧ z ∈ circ n k l}

/-- Edges: connected components of the union of circles with the vertices removed. -/
noncomputable def edges (n : ℕ) : Set (Set ℂ) :=
  {e | ∃ z ∈ curves n \ verts n, e = connectedComponentIn (curves n \ verts n) z}

/-- Faces: bounded connected components of the complement of the union of circles. -/
noncomputable def faces (n : ℕ) : Set (Set ℂ) :=
  {F | ∃ z ∈ (curves n)ᶜ, F = connectedComponentIn (curves n)ᶜ z ∧ Bornology.IsBounded F}

/-- `T n k`: the number of faces having exactly `k` edges on their frontier. -/
noncomputable def T (n k : ℕ) : ℕ :=
  Set.ncard {F ∈ faces n | Set.ncard {e ∈ edges n | e ⊆ frontier F} = k}

/-- The four conjectures of A359009. -/
theorem main :
    (∀ n : ℕ, 2 ≤ n → Odd n → ∀ z ∈ verts n, z ∉ Set.range (pt n) →
        Set.ncard {C : Set ℂ | ∃ i j : Fin n, i ≠ j ∧ C = circ n i j ∧ z ∈ C} = 2) ∧
      (∀ n : ℕ, 2 < n → (n - 2) % 4 = 0 → T n 2 = n) ∧
      (∀ n : ℕ, 2 ≤ n → n % 4 = 0 → ∃ k : ℕ, 2 ≤ k ∧ T n 2 = k * n) ∧
      (∀ n : ℕ, 2 ≤ n → Odd n → T n 2 = 0) := by
  sorry

end OMA.S_oeis_a359009