import Mathlib

/-!
# Can projecting a simplex onto orthogonal subspaces expose the same vertices and edges?

Source: https://mathoverflow.net/questions/309912 (M. Winter, 2018)
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

The question: let `S ⊂ ℝⁿ` be the regular `n`-dimensional simplex, `n ≥ 4`, and let `V, W ⊂ ℝⁿ`
be two orthogonal subspaces of dimension at least `2` (not necessarily of the same dimension, not
necessarily with `V ⊕ W = ℝⁿ`). Write `S_V`, `S_W` for the orthogonal projections of `S` onto them.
Can it happen that `S_V` and `S_W` expose all vertices of `S` and expose exactly the same edges of
`S`? `main` states that it can. This is the question as asked; the source adds that examples whose
projections are not neighborly would be especially interesting, which is not part of the question
(it also says that an explicit example of any kind would be welcome).

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`. The regular simplex is given by its `n + 1` vertices `v`, all
  at the same positive distance `d` from each other. Any two regular `n`-simplices in `ℝⁿ` differ by
  a similarity `x ↦ c • A x + t` with `A` orthogonal. Replacing `V, W` by `A V, A W` keeps them
  orthogonal and of the same dimensions, and the projections of the two simplices then differ by
  the same kind of map (the translation part only translates the projected polytope), which does
  not change which faces are exposed. So asking for some regular simplex is the same as asking for
  the regular one.
* The orthogonal projection onto `V` is `V.starProjection : ℝⁿ →L[ℝ] ℝⁿ`.
* Exposed faces. The source says that a face of `S` is exposed in a projection if it is mapped onto
  the boundary of the projection, and uses the word in the combinatorial sense of polytope faces:
  its notes say that the sets of edges that can be exposed are exactly the edge graphs of
  polytopes, and it calls a projection neighborly exactly when all edges are exposed. So an exposed
  vertex is a vertex of `S_V` and an exposed edge an edge of `S_V`. We use the standard notion that
  makes this precise (a face strictly preserved by the projection, as in Ziegler, Lectures on
  Polytopes, Section 7.1): the face of `S` spanned by the vertices in `F` is exposed by `π` if its
  image is an exposed face of `π(S)` and the only points of `S` that `π` maps into that image are
  the points of the face itself. The weaker literal reading, that the image of the face merely lies
  in the relative boundary of `π(S)`, does not fit the source's notes: for a projection onto a
  square pyramid, all ten segments between projected vertices lie in the boundary (the base
  diagonals lie in the base), although the pyramid is not neighborly.
-/

namespace OMA.S_mo_309912

open Set

/-- The face of the simplex with vertices `v` spanned by the vertices in `F` is exposed in the
projection `π`: its image is an exposed face of the projected simplex, and the only points of the
simplex mapped into that image are the points of the face. -/
def ExposedIn {n : ℕ} (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n))
    (π : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (F : Set (Fin (n + 1))) :
    Prop :=
  IsExposed ℝ (π '' convexHull ℝ (range v)) (π '' convexHull ℝ (v '' F)) ∧
    convexHull ℝ (range v) ∩ π ⁻¹' (π '' convexHull ℝ (v '' F)) = convexHull ℝ (v '' F)

/-- For some `n ≥ 4`, the regular `n`-simplex has orthogonal projections onto two orthogonal
subspaces of dimension at least `2` that both expose every vertex and expose the same edges. -/
theorem main :
    ∃ n : ℕ, 4 ≤ n ∧
      ∃ (v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)) (d : ℝ), 0 < d ∧
        (∀ i j, i ≠ j → dist (v i) (v j) = d) ∧
        ∃ V W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
          V ⟂ W ∧ 2 ≤ Module.finrank ℝ V ∧ 2 ≤ Module.finrank ℝ W ∧
          (∀ i, ExposedIn v V.starProjection {i}) ∧
          (∀ i, ExposedIn v W.starProjection {i}) ∧
          ∀ i j, i ≠ j →
            (ExposedIn v V.starProjection {i, j} ↔ ExposedIn v W.starProjection {i, j}) := by
  sorry

end OMA.S_mo_309912
