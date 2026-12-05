import Mathlib

/-!
# Constructing an n-simplex at the border of a n-ball by orthogonal hyperplanes

Source: https://mathoverflow.net/questions/477283
Credit: @Andyi955

Choose `n` vectors `v_1, ..., v_n` on the boundary of an `n`-dimensional Euclidean ball that
together form an `(n - 1)`-simplex, and place at each vector `v_i` the affine `(n - 1)`-hyperplane
orthogonal to `v_i` (the tangent hyperplane to the sphere at `v_i`). The question asks whether the
region enclosed by these `n` orthogonal hyperplanes together with the `(n - 1)`-simplex forms an
`n`-simplex.

## Encoding

* By translation and positive scaling, the `n`-dimensional ball is normalized to the closed unit
  ball in `EuclideanSpace ℝ (Fin n)`, so its boundary is the unit sphere `{v | ‖v‖ = 1}`.
* Dimension `n` satisfies `2 ≤ n` (for `n = 1`, a single boundary point `v_0` has `H_0 = H_1 = {v_0}`
  and does not enclose a `1`-simplex).
* The `n` vectors `v : Fin n → EuclideanSpace ℝ (Fin n)` forming an `(n - 1)`-simplex is expressed
  as `AffineIndependent ℝ v`.
* `tangentHyperplane v` is the affine hyperplane through `v` orthogonal to `v`, i.e.,
  `{x | inner ℝ (x - v) v = 0}`.
* `facetHyperplane s k` is the affine hyperplane spanned by the `k`-th facet of an `n`-simplex
  `s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n`, i.e., `affineSpan ℝ (s.points '' {k}ᶜ)`.
* The claim that the `n` orthogonal hyperplanes together with the affine hyperplane
  `affineSpan ℝ (Set.range v)` of the `(n - 1)`-simplex enclose an `n`-simplex is encoded in the
  weakest geometric form: there exists an `n`-simplex `s` in `EuclideanSpace ℝ (Fin n)` whose
  `n + 1` facet hyperplanes are `affineSpan ℝ (Set.range v)` and `tangentHyperplane (v i)` for
  `i : Fin n`.
-/

namespace OMA.S_mo_477283

/-- The affine hyperplane through `v` orthogonal to `v` (tangent hyperplane to the sphere of radius
`‖v‖` at `v`). -/
def tangentHyperplane {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | inner ℝ (x - v) v = 0}

/-- The affine hyperplane spanned by the facet opposite vertex `k` of an `n`-simplex `s`. -/
def facetHyperplane {n : ℕ} (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (k : Fin (n + 1)) : Set (EuclideanSpace ℝ (Fin n)) :=
  (affineSpan ℝ (s.points '' {k}ᶜ) : Set (EuclideanSpace ℝ (Fin n)))

/-- **MathOverflow #477283**: Given `n ≥ 2` and `n` affinely independent unit vectors
`v_1, ..., v_n` on the unit sphere in `ℝ^n`, do the `n` orthogonal affine hyperplanes at `v_i`
together with the affine hyperplane of the `(n - 1)`-simplex enclose an `n`-simplex? -/
theorem main :
    ∀ (n : ℕ), 2 ≤ n →
      ∀ (v : Fin n → EuclideanSpace ℝ (Fin n)),
        (∀ i, ‖v i‖ = 1) →
        AffineIndependent ℝ v →
        ∃ s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n,
          Set.range (facetHyperplane s) =
            insert (affineSpan ℝ (Set.range v) : Set (EuclideanSpace ℝ (Fin n)))
              (Set.range (fun i => tangentHyperplane (v i))) := by
  sorry

end OMA.S_mo_477283
