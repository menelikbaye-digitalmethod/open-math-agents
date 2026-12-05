import Mathlib

/-!
# OEIS A359064: trees whose Laplacian has ceiling((d+1)/3) eigenvalues in [0, 1)

Source: https://oeis.org/A359064
Credit: Sudharsan Rajendiran

A359064(n) (offset 5) is the number of trees of order `n` such that the number of eigenvalues of the
Laplacian matrix in the interval `[0, 1)` equals `ceiling((d + 1)/3)`, where `d` is the diameter of the
tree. Conjecture from Guo et al. (quoted in the entry): `a(n) / A000055(n) → 0` as `n → ∞`, where
A000055(n) is the number of trees with `n` unlabeled nodes. We state this limit.

Conventions: trees are counted up to isomorphism, as the number of isomorphism classes of trees on the
vertex set `Fin n`. Eigenvalues are counted with multiplicity, as the real roots of the characteristic
polynomial of the Laplacian `G.lapMatrix ℝ` (a real symmetric matrix, so all its eigenvalues are real).
`ceiling((d + 1)/3) = (d + 3) / 3` in natural-number division, with `d = G.diam`. Remark: this literal
reading reproduces the listed terms for `n = 6, ..., 14`, but gives 3 instead of the listed 2 at `n = 5`
(all three trees on 5 vertices qualify); a single term does not affect the limit.
-/

namespace OMA.S_oeis_a359064

/-- The isomorphism class of a graph on `Fin n`. -/
def isoClass {n : ℕ} (G : SimpleGraph (Fin n)) : Set (SimpleGraph (Fin n)) :=
  {H | Nonempty (G ≃g H)}

open Classical in
/-- The number of Laplacian eigenvalues of `G` in `[0, 1)` equals `ceiling((diam G + 1)/3)`. -/
noncomputable def Good {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ((G.lapMatrix ℝ).charpoly.roots.filter (fun x => 0 ≤ x ∧ x < 1)).card = (G.diam + 3) / 3

/-- A000055(n): the number of trees on `n` unlabeled vertices. -/
noncomputable def numTrees (n : ℕ) : ℕ :=
  {S : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n), G.IsTree ∧ S = isoClass G}.ncard

/-- A359064(n): the number of trees on `n` unlabeled vertices satisfying `Good`. -/
noncomputable def a (n : ℕ) : ℕ :=
  {S : Set (SimpleGraph (Fin n)) | ∃ G : SimpleGraph (Fin n), G.IsTree ∧ Good G ∧ S = isoClass G}.ncard

theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (numTrees n : ℝ)) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_oeis_a359064
