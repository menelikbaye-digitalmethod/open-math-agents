import Mathlib

/-!
# Existence of a honeycomb composed by nearly-hyperspherical $d$-dimensional cells having the same shape and size

Source: https://mathoverflow.net/questions/370086
Credit: @lucataco

The question (asked by Penelope Benenati): let `H` be the class of all honeycombs composed by
`d`-dimensional cells `C` having all the same shape and size in a `d`-dimensional space. Let
`s(C)` and `l(C)` be respectively the length of the smallest and of the largest segment obtained
through an orthogonal projection of `C` onto a straight line, over all straight lines of the
space, and for a honeycomb `h` put `b(h) = l(C) / s(C)`. The question asks to prove or disprove
the conjecture: there exists a constant `c` (that does not depend on `d`) such that, for all
`d > 1`, there is a `d`-dimensional honeycomb `h` with `b(h) ≤ c`.

Status on the page: there is no answer. In the comments, fedja points to a theorem of Rogers
(1950) on lattices whose covering radius is at most three times the packing radius, and says
that the Voronoi cells of such a lattice give `c ≤ 3`; Yoav Kallus adds a reference for the
asymptotic bound `2 + o(1)`. The asker took this as a confirmation of the conjecture.

What `main` states: exactly the conjecture, with the following encoding.

* The space is `EuclideanSpace ℝ (Fin d)`.
* A cell (`IsCell`) is a convex polytope with non-empty interior: a bounded set which is the
  intersection of finitely many closed half-spaces `{x | ⟪a, x⟫ ≤ β}` and whose interior is
  not empty (this is what makes it `d`-dimensional).
* A honeycomb with cell `C` (`IsHoneycomb C cells`) is a set `cells` of subsets of the space
  such that every member is the image of `C` under an isometry of the space (the cells have the
  same shape and size as `C`), the members cover the whole space, and two different members
  have disjoint interiors. It is not required that the cells meet face to face.
* For a unit vector `u`, `projLength C u` is the length of the orthogonal projection of `C` onto
  the line spanned by `u`: the projection is the segment between the infimum and the supremum of
  `⟪u, x⟫` over `x ∈ C`. `maxProj C` and `minProj C` are the supremum and the infimum of these
  lengths over all unit vectors `u`, that is `l(C)` and `s(C)`, and `b(h)` is
  `maxProj C / minProj C`. For a cell, `minProj C` is positive, so the real division is the
  genuine quotient.

Nothing in the question is left out: the constant `c` is chosen before the dimension `d`, and
`d` ranges over all natural numbers `d > 1`. The side remark of the asker in the comments (how
the best constant depends on `d` if no uniform constant exists) is not stated.
-/

namespace OMA.S_mo_370086

/-- The length of the segment obtained by projecting `C` orthogonally onto the line spanned by
the unit vector `u`. -/
noncomputable def projLength {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun x => inner ℝ u x) '' C) - sInf ((fun x => inner ℝ u x) '' C)

/-- `l(C)`: the length of the largest projection of `C` onto a line. -/
noncomputable def maxProj {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨆ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, projLength C u

/-- `s(C)`: the length of the smallest projection of `C` onto a line. -/
noncomputable def minProj {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ⨅ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, projLength C u

/-- A `d`-dimensional cell: a convex polytope (a bounded intersection of finitely many closed
half-spaces) with non-empty interior. -/
def IsCell {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  Bornology.IsBounded C ∧ (interior C).Nonempty ∧
    ∃ H : Finset (EuclideanSpace ℝ (Fin d) × ℝ), C = {x | ∀ p ∈ H, inner ℝ p.1 x ≤ p.2}

/-- `cells` is a honeycomb of the `d`-dimensional Euclidean space all of whose cells have the
same shape and size as the cell `C`. -/
structure IsHoneycomb {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d)))
    (cells : Set (Set (EuclideanSpace ℝ (Fin d)))) : Prop where
  /-- `C` is a `d`-dimensional convex polytope. -/
  cell : IsCell C
  /-- Every cell is congruent to `C`. -/
  congruent : ∀ P ∈ cells, ∃ g : EuclideanSpace ℝ (Fin d) ≃ᵢ EuclideanSpace ℝ (Fin d), P = g '' C
  /-- The cells fill the space. -/
  cover : ⋃₀ cells = Set.univ
  /-- Different cells do not overlap. -/
  interiors_disjoint : ∀ P ∈ cells, ∀ Q ∈ cells, P ≠ Q → Disjoint (interior P) (interior Q)

theorem main : ∃ c : ℝ, ∀ d : ℕ, 1 < d →
    ∃ (C : Set (EuclideanSpace ℝ (Fin d))) (cells : Set (Set (EuclideanSpace ℝ (Fin d)))),
      IsHoneycomb C cells ∧ maxProj C / minProj C ≤ c := by
  sorry

end OMA.S_mo_370086
