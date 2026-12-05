import Mathlib

/-!
# The constant in the longest convex chain problem is 3 (arXiv:1907.05379)

Source: https://arxiv.org/abs/1907.05379
Credit: Sudharsan Rajendiran

Let `T ⊂ ℝ²` be a triangle with vertices `p₀, p₁, p₂` and let `X_n` be a sample of `n`
independent uniform random points of `T`. A subset `Y ⊆ X_n` is a convex chain in `T` (from `p₀`
to `p₂`) if the convex hull of `Y ∪ {p₀, p₂}` is a convex polygon with exactly `|Y| + 2` vertices;
`L_n` is the largest size `|Y|` of a convex chain. Theorem 2.1 of the thesis (Ambrus) proves that
`E L_n / n^{1/3}` tends to a constant `α` with `1.57 < α < 3.43`; based on numerical experiments
the author conjectures that `α = 3`. We state this conjecture, not the proved bounds.

Conventions:
* Points of the plane are `ℝ × ℝ`; the triangle is the convex hull of three affinely independent
  points, and the sample `x : Fin n → ℝ × ℝ` is distributed according to normalised Lebesgue
  measure on `T^n`, so `E L_n = (area T)^{-n} ∫_{T^n} L_n(x) dx`.
* `Y ∪ {p₀, p₂}` having exactly `|Y| + 2` hull vertices means `p₀ ≠ p₂`, `p₀, p₂ ∉ Y`, and every
  point of `S = Y ∪ {p₀, p₂}` is a vertex (extreme point) of the convex hull of `S`, i.e. no point
  of `S` lies in the convex hull of the other points of `S`.
* `L_n(x)` is the largest `|Y|` over subsets `Y` of the set of sample points that are convex
  chains (the empty chain has length `0`). The constant `α` does not depend on the triangle
  (affine invariance), so we quantify over all triangles.
-/

namespace OMA.S_arxiv_1907_05379

open MeasureTheory Filter

/-- `Y` is a convex chain from `p₀` to `p₂`: the convex hull of `Y ∪ {p₀, p₂}` is a convex
polygon whose vertices are exactly the `|Y| + 2` points of `Y ∪ {p₀, p₂}`. -/
def IsConvexChain (p₀ p₂ : ℝ × ℝ) (Y : Finset (ℝ × ℝ)) : Prop :=
  p₀ ≠ p₂ ∧ p₀ ∉ Y ∧ p₂ ∉ Y ∧
    ∀ z ∈ (insert p₀ (insert p₂ Y) : Set (ℝ × ℝ)),
      z ∉ convexHull ℝ ((insert p₀ (insert p₂ Y) : Set (ℝ × ℝ)) \ {z})

open Classical in
/-- `L_n(x)`: the maximal length of a convex chain from `p₀` to `p₂` among the points of the
sample `x`. -/
noncomputable def longestChain (p₀ p₂ : ℝ × ℝ) {n : ℕ} (x : Fin n → ℝ × ℝ) : ℕ :=
  (((Finset.univ.image x).powerset.filter fun Y => IsConvexChain p₀ p₂ Y).image
    Finset.card).sup id

/-- The triangle with vertices `p₀, p₁, p₂`. -/
def triangle (p₀ p₁ p₂ : ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ {p₀, p₁, p₂}

/-- `E L_n`: the expectation of `L_n` for `n` independent uniform points of the triangle. -/
noncomputable def expectedLongest (p₀ p₁ p₂ : ℝ × ℝ) (n : ℕ) : ℝ :=
  (∫ x in Set.pi Set.univ (fun _ : Fin n => triangle p₀ p₁ p₂),
      (longestChain p₀ p₂ x : ℝ)) / ((volume (triangle p₀ p₁ p₂)).toReal) ^ n

/-- Conjecture (arXiv:1907.05379, Chapter 2): `E L_n / n^{1/3} → 3`. -/
theorem main : ∀ p₀ p₁ p₂ : ℝ × ℝ, AffineIndependent ℝ ![p₀, p₁, p₂] →
    Tendsto (fun n : ℕ => expectedLongest p₀ p₁ p₂ n / (n : ℝ) ^ ((1 : ℝ) / 3))
      atTop (nhds 3) := by sorry

end OMA.S_arxiv_1907_05379
