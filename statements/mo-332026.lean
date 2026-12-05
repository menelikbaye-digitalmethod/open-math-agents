import Mathlib

/-!
# Existence of $1$-Lipschitz map between triangles

Source: https://mathoverflow.net/questions/332026
Credit: @pankajarm

What is stated: the question says that a Euclidean triangle T majorizes T' if there is a
1-Lipschitz map sending vertices to vertices and sides to sides, gives the sufficient condition
that the side lengths satisfy the strong triangle inequalities
l_i + l_j - l_k >= l_i' + l_j' - l_k' for all pairwise distinct i, j, k, and records that this
condition is NOT necessary. `main` is a concrete instance of that recorded fact. For the
triangle T with vertices A = (-16,0), B = (16,0), C = (0,12) (sides 20, 20, 32) and the triangle
T' with vertices A' = (-5,0), B' = (5,0), C' = (0,12) (sides 13, 13, 10):
(first conjunct) there is a 1-Lipschitz map f of the plane with f A = A', f B = B', f C = C'
which maps each side of T onto the corresponding side of T', so T majorizes T';
(second conjunct) for every labeling sigma of the sides of T' by the indices of the sides of T,
some strong triangle inequality fails: there are pairwise distinct i, j, k with
l_i + l_j - l_k < l'_{sigma i} + l'_{sigma j} - l'_{sigma k}.
Reading choices: the plane is `EuclideanSpace ℝ (Fin 2)`; the map is defined on the whole plane
(so it restricts to the triangle or to its boundary, whichever domain is intended) and
1-Lipschitz is `LipschitzWith 1`; sides are closed segments and sides to sides is read as the
image of each side being exactly the corresponding side; l = (|BC|, |CA|, |AB|) and
l' = (|B'C'|, |C'A'|, |A'B'|); the failure of the strong triangle inequalities is stated for all
permutations sigma, so it does not depend on how the two triangles are labeled.
Asks left out: the actual question, necessary and sufficient conditions for T to majorize T', is
not covered, and the sufficiency of the strong triangle inequalities is not proved either; only
the recorded non-necessity is stated, on one explicit pair of triangles.
How it is settled: proved in the proof file: f is the linear map (x, y) -> (5x/16, y), which
contracts distances and maps T onto T'; the side lengths are computed, and
l_0 + l_1 - l_2 = 8 while every such combination for T' is at least 10.
-/

namespace OMA.S_mo_332026

/-- The Euclidean plane. -/
abbrev E := EuclideanSpace ℝ (Fin 2)

noncomputable def A : E := !₂[-16, 0]
noncomputable def B : E := !₂[16, 0]
noncomputable def C : E := !₂[0, 12]
noncomputable def A' : E := !₂[-5, 0]
noncomputable def B' : E := !₂[5, 0]
noncomputable def C' : E := !₂[0, 12]

/-- Side lengths of T. -/
noncomputable def l : Fin 3 → ℝ := ![dist B C, dist C A, dist A B]

/-- Side lengths of T'. -/
noncomputable def l' : Fin 3 → ℝ := ![dist B' C', dist C' A', dist A' B']

theorem main :
    (∃ f : E → E, LipschitzWith 1 f ∧ f A = A' ∧ f B = B' ∧ f C = C' ∧
      f '' segment ℝ A B = segment ℝ A' B' ∧
      f '' segment ℝ B C = segment ℝ B' C' ∧
      f '' segment ℝ C A = segment ℝ C' A') ∧
    ∀ σ : Equiv.Perm (Fin 3), ∃ i j k : Fin 3, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      l i + l j - l k < l' (σ i) + l' (σ j) - l' (σ k) := by sorry

end OMA.S_mo_332026
