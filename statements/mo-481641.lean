import Mathlib

/-!
# What is the best way to subdivide a simplex?

Source: https://mathoverflow.net/questions/481641
Credit: @zarnab222-dev

The source embeds the k-simplex in R^(k+1) with vertices the unit vectors e_0, ..., e_k (edges of length sqrt 2)
and asserts: if we just use barycentric subdivision, the longest edges have length sqrt(k/(k+1)), whereas the
shortest edges have length 1/sqrt(k(k+1)), so the ratio is k.
The edges of the barycentric subdivision join the barycentres of two faces F, G with F a proper subset of G.
Faces are nonempty subsets of Fin (k+1); the barycentre of F has coordinate 1/|F| on F and 0 elsewhere.
Stated here for every k at least 1: every such edge has length between 1/sqrt(k(k+1)) and sqrt(k/(k+1)),
and both values are attained (so the ratio of longest to shortest edge is k).
-/

namespace OMA.S_mo_481641

/-- The barycentre of the face `F` of the standard simplex in `R^(k+1)`. -/
noncomputable def bary {k : ℕ} (F : Finset (Fin (k + 1))) : Fin (k + 1) → ℝ :=
  fun i => if i ∈ F then 1 / (F.card : ℝ) else 0

/-- Euclidean length of the edge between the barycentres of the faces `F` and `G`. -/
noncomputable def edgeLen {k : ℕ} (F G : Finset (Fin (k + 1))) : ℝ :=
  Real.sqrt (∑ i, (bary F i - bary G i) ^ 2)

theorem main : ∀ k : ℕ, 1 ≤ k →
    (∀ F G : Finset (Fin (k + 1)), F.Nonempty → F ⊂ G →
      1 / Real.sqrt ((k : ℝ) * (k + 1)) ≤ edgeLen F G ∧
        edgeLen F G ≤ Real.sqrt ((k : ℝ) / (k + 1))) ∧
    (∃ F G : Finset (Fin (k + 1)), F.Nonempty ∧ F ⊂ G ∧
      edgeLen F G = Real.sqrt ((k : ℝ) / (k + 1))) ∧
    (∃ F G : Finset (Fin (k + 1)), F.Nonempty ∧ F ⊂ G ∧
      edgeLen F G = 1 / Real.sqrt ((k : ℝ) * (k + 1))) := by
  sorry

end OMA.S_mo_481641
