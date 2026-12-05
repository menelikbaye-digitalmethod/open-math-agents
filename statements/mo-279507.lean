import Mathlib

/-!
# Kalai's `3 ^ d` conjecture

Source: https://mathoverflow.net/questions/279507
Credit: @crapimge

The source states Gil Kalai's `3 ^ d` conjecture: every `d`-dimensional polytope with central
symmetry has at least `3 ^ d` faces -- vertices, edges, ..., facets and the polytope itself, but
not the empty set -- and records that it is known for `d <= 4`. The question asked there is for a
combinatorial interpretation of the conjecture (through the isometry group of a parallelotope);
the conjecture itself is the proposition stated below, and it is open in general. The cube and its
dual the octahedron (and the parallelogram for `d = 2`) attain the bound, so it is sharp: the
`d`-cube has `sum_k C(d, k) 2 ^ k = 3 ^ d` faces in all.

Conventions:
* A `d`-dimensional polytope is the convex hull of a finite set in `R ^ d` whose affine hull is
  the whole space, i.e. `affineSpan R P = top`: this is the full-dimensional reading of
  `d dimensional`.
* Central symmetry: `P` is invariant under `x -> 2 c - x` for some centre `c`; for a polytope
  this is the usual central symmetry about `c`.
* A face is `P` itself, or the nonempty set of points of `P` maximising a nonzero linear
  functional on `P`. Every face of a polytope is exposed in this way, and the empty set is not a
  face. All dimensions of faces are counted at once.
-/

namespace OMA.S_mo_279507

open Set

variable {d : ℕ}

/-- `P` is a `d`-dimensional polytope in `R ^ d`: the convex hull of a finite set, of full affine
dimension. -/
def IsPolytope (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∃ S : Finset (EuclideanSpace ℝ (Fin d)), convexHull ℝ (S : Set _) = P) ∧
    affineSpan ℝ P = ⊤

/-- `P` is centrally symmetric: there is a centre `c` such that `P` is invariant under the
reflection `x -> 2 c - x`. -/
def IsCentrallySymmetric (P : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c : EuclideanSpace ℝ (Fin d), P = (fun x => 2 • c - x) '' P

/-- `F` is a face of `P`: `P` itself, or the nonempty maximiser set on `P` of a nonzero linear
functional. A nonzero linear functional is `x -> l(x)` with `l` nonzero, the same thing as the
inner product with a nonzero vector, so this is the usual notion of face (a polytope's faces are
exactly its exposed faces), with `P` itself allowed and the empty set excluded. -/
def IsFace (P F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (F = P ∧ F.Nonempty) ∨
    ∃ l : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ, l ≠ 0 ∧ ∃ b : ℝ,
      (∀ x ∈ P, l x ≤ b) ∧ F = {x ∈ P | l x = b} ∧ F.Nonempty

/-- Kalai's `3 ^ d` conjecture: a centrally symmetric `d`-dimensional polytope has at least
`3 ^ d` faces, the polytope itself included and the empty set excluded. -/
theorem main :
    ∀ (d : ℕ) (P : Set (EuclideanSpace ℝ (Fin d))), IsPolytope P → P.Nonempty →
      IsCentrallySymmetric P →
      3 ^ d ≤ Nat.card {F : Set (EuclideanSpace ℝ (Fin d)) // IsFace P F} := by
  sorry

end OMA.S_mo_279507