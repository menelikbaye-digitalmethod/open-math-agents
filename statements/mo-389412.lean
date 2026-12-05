import Mathlib

/-!
# An easy way to recognize the edges of an orbit polytope?

Source: https://mathoverflow.net/questions/389412
Credit: @faddat

The question: Given a finite (orthogonal) matrix group Gamma in O(R^d) and a point x in R^d.
The corresponding orbit polytope is Orb(Gamma, x) := conv { T x | T in Gamma }. ...
Question: Given vertices v, w of P, is it true that conv{v, w} is an edge of P if and only if
the linear functional < v + w , . > (as map on the vertices of P) is maximized exactly on v
and w?

Formalisation choices.
* Gamma is a subgroup `G` of `Matrix.orthogonalGroup (Fin d) ℝ` that is finite as a type; it
  acts on `Fin d → ℝ` by `Matrix.mulVec`, and the inner product is the dot product `⬝ᵥ`.
* `orb d G x` is the orbit `{ T x | T ∈ G }`, and `P` is its convex hull.
* Every point of the orbit is a vertex of `P` (all orbit points lie on one sphere about the
  origin) and every vertex of `P` is an orbit point, so `vertices v, w of P` is expressed as
  `v ∈ orb d G x`, `w ∈ orb d G x`; they are taken distinct, as an edge needs two endpoints.
* `conv{v, w}` is `segment ℝ v w`. It `is an edge of P` when it is a face of `P`; the faces of
  a polytope are exactly its exposed faces, so this is `IsExposed ℝ P (segment ℝ v w)`
  (the segment is the set of maximisers on `P` of some linear functional).
* `< v + w , . >` is maximized exactly on `v` and `w` among the vertices: the set of orbit
  points `u` at which `(v + w) ⬝ᵥ u` attains its maximum over the orbit equals `{v, w}`.

The statement is the asked equivalence, for all `d`, `G`, `x`, `v`, `w`.
-/

namespace OMA.S_mo_389412

/-- The orbit of `x` under the finite orthogonal matrix group `G`. -/
def orb (d : ℕ) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)) (x : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {y | ∃ T ∈ G, Matrix.mulVec (T : Matrix (Fin d) (Fin d) ℝ) x = y}

/-- Two distinct vertices of an orbit polytope span an edge iff `⟨v + w, ·⟩` is maximized on the
vertices exactly at `v` and `w`. -/
theorem main : ∀ (d : ℕ) (G : Subgroup (Matrix.orthogonalGroup (Fin d) ℝ)), Finite G →
    ∀ x v w : Fin d → ℝ, v ∈ orb d G x → w ∈ orb d G x → v ≠ w →
      (IsExposed ℝ (convexHull ℝ (orb d G x)) (segment ℝ v w) ↔
        {u | u ∈ orb d G x ∧ ∀ y ∈ orb d G x, (v + w) ⬝ᵥ y ≤ (v + w) ⬝ᵥ u} = {v, w}) := by
  sorry

end OMA.S_mo_389412
