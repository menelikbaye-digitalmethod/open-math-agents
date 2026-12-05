import Mathlib

/-!
# Diagonal contractions of the cube never lower the dimension of the containing face

Source: https://arxiv.org/abs/2110.09711, Lemma 3.3 (Yan-fang Zhang and Yan-li Xu,
"Dimension drop of connected part of slicing self-affine sponges")

Let z0 be a boundary point of the cube [0,1]^d and let F be the containing face of z0, that is,
the face of the cube having z0 in its relative interior. Let g(x)_j = a_j x_j + t_j be a diagonal
affine map with all a_j in (0,1) which maps the cube into itself, and let F' be the containing
face of g(z0). Then (i) g(F) is contained in F', and (ii) either F' = F or dim F' ≥ dim F + 1.

Modelling notes. By the paper's Lemma 3.1 the faces of the cube are exactly the sets obtained by
fixing the coordinates in a set B at values in {0,1} and letting the remaining coordinates range
over [0,1]; the dimension of such a face is the number of non-fixed coordinates, and its relative
interior consists of the points whose non-fixed coordinates lie strictly between 0 and 1. Hence
the containing face of a point z of the cube is the set `containingFace z` of points of the cube
agreeing with z in every coordinate where z is 0 or 1, and its dimension is the number
`faceDim z` of coordinates of z lying strictly between 0 and 1. The cube is the order interval
`Set.Icc 0 1` in `Fin d → ℝ`, and its boundary is its topological frontier. This is a lemma
proved in the paper; it is not the paper's main theorem.
-/

namespace OMA.S_arxiv_2110_09711

/-- The containing face in the cube `[0,1]^d` of a point `z` of the cube: all points of the cube
which agree with `z` in every coordinate where `z` equals `0` or `1`. -/
def containingFace {d : ℕ} (z : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ Set.Icc (0 : Fin d → ℝ) 1 ∧ ∀ j, (z j = 0 ∨ z j = 1) → x j = z j}

/-- The dimension of the containing face of `z`: the number of coordinates of `z` lying strictly
between `0` and `1`. -/
noncomputable def faceDim {d : ℕ} (z : Fin d → ℝ) : ℕ :=
  (Finset.univ.filter (fun j => 0 < z j ∧ z j < 1)).card

/-- The diagonal affine map `g(x)_j = a_j x_j + t_j`. -/
def diagMap {d : ℕ} (a t : Fin d → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun j => a j * x j + t j

theorem main : ∀ (d : ℕ) (a t z0 : Fin d → ℝ),
    (∀ j, a j ∈ Set.Ioo (0 : ℝ) 1) →
    Set.MapsTo (diagMap a t) (Set.Icc (0 : Fin d → ℝ) 1) (Set.Icc (0 : Fin d → ℝ) 1) →
    z0 ∈ frontier (Set.Icc (0 : Fin d → ℝ) 1) →
    diagMap a t '' containingFace z0 ⊆ containingFace (diagMap a t z0) ∧
      (containingFace (diagMap a t z0) = containingFace z0 ∨
        faceDim z0 + 1 ≤ faceDim (diagMap a t z0)) := by
  sorry

end OMA.S_arxiv_2110_09711
