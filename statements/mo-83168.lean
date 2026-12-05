import Mathlib

/-!
# Solid angles of integer polytopal cones in the weight lattice of `sl(n)`

Source: https://mathoverflow.net/questions/83168 (Theo Johnson-Freyd, 11 December 2011).
Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain

The question (quoted from the source):

> To begin, take the Euclidean space `ℝ^n`, and the vector `(1,1,…,1)`, and its orthogonal
> `(n-1)`-dimensional hyperplane. Let's call this hyperplane `𝔥` [...]. There is the orthogonal
> projection `ℝ^n → 𝔥`. Define a lattice `Λ` inside `𝔥` as the image of the standard
> `ℤ^n ⊆ ℝ^n` under this projection. [...]
> Pick `n-2` points in `Λ`; then there is an `(n-2)`-dimensional hyperplane in `𝔥` passing
> through those points and the origin. With one more bit of data (an orientation, say) those
> points pick out a half-space (say as those `x ∈ 𝔥` so that a certain determinant is positive).
> For want of a better term, let me call an *integer polytopal cone* (the closure of) a region
> formed by taking intersections and unions of finitely many such half-spaces. [...]
> For any integer polytopal cone `C`, I can measure its *solid angle measure* (normalized so
> that the solid angle measure of `𝔥` is `1`). Namely, let `B` denote the unit ball in `𝔥`, and
> `Vol` the standard Euclidean volume function; then the solid angle measure of `C` is
> `|C| = Vol(C ∩ B) / Vol(B)`. [...]
> If `C` is an integer polytopal cone, is `|C|` necessarily rational?

This file states the highlighted question: for every `n ≥ 2`, every integer polytopal cone has
rational solid angle measure.

Reading choices (for the reviewer):

* `𝔥 = H n` is the kernel of the coordinate-sum functional on `EuclideanSpace ℝ (Fin n)`, as a
  submodule; its subtype carries the induced inner product, the induced Borel structure, and
  Mathlib's `measureSpaceOfInnerProductSpace` volume, i.e. the standard Euclidean volume of `𝔥`.
  Any other normalization of Lebesgue measure on `𝔥` cancels in the ratio `|C|`.
* `Λ = Lam n` is written as the explicit orthogonal projection `z ↦ z - (avg z) • (1,…,1)` of
  integer vectors `z ∈ ℤ^n`.
* The half-space attached to points `p₁, …, p_{n-2} ∈ Λ` and an orientation `pos : Bool` is
  `{x ∈ 𝔥 | 0 ≤ ± det [p₁ | … | p_{n-2} | x | (1,…,1)]}`, the determinant of the `n × n` matrix
  with these columns (the sign is `+` for `pos = true`, `-` for `pos = false`). It is taken
  closed, since the asker takes the closure. Closing each half-space instead of the final region
  changes the region only inside finitely many hyperplanes, a null set, so `|C|` is unaffected.
* Degenerate choices of the points are allowed: then the determinant vanishes identically and
  the half-space is all of `𝔥`, whose measure `1` is rational, so nothing is gained by them.
* 'Finitely many' intersections and unions: the inductive predicate `IsIntPolyCone` closes the
  half-spaces under binary intersection and binary union.
* `|C| = solidAngle n C` is the ratio of the (real-valued) volumes of `C ∩ B` and `B`, `B` the
  open unit ball of `𝔥`.
* Not formalized: the follow-up questions 'what are the number-theoretic properties of `|C|`'
  and 'is there a large class of cones with `|C| ∈ ℚ`'.
-/

namespace OMA.S_mo_83168

open MeasureTheory

/-- The coordinate-sum functional `x ↦ x₀ + ⋯ + x_{n-1}` on `ℝⁿ`. -/
noncomputable def sumFun (n : ℕ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ where
  toFun x := ∑ i, x i
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.mul_sum]

/-- The hyperplane `𝔥 ⊆ ℝⁿ` orthogonal to `(1,…,1)`. -/
noncomputable def H (n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (sumFun n)

/-- The lattice `Λ ⊆ 𝔥`: orthogonal projections `z - (avg z) • (1,…,1)` of integer vectors. -/
def Lam (n : ℕ) : Set (H n) :=
  {x | ∃ z : Fin n → ℤ, (x : EuclideanSpace ℝ (Fin n)) =
      WithLp.toLp 2 (fun i => (z i : ℝ) - (∑ j, (z j : ℝ)) / n)}

/-- The `n × n` matrix with columns `p₁, …, p_{n-2}, x, (1,…,1)`. -/
noncomputable def detMat (n : ℕ) (p : Fin (n - 2) → H n) (x : H n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if h : (j : ℕ) < n - 2 then (p ⟨j, h⟩ : EuclideanSpace ℝ (Fin n)) i
    else if (j : ℕ) = n - 2 then (x : EuclideanSpace ℝ (Fin n)) i else 1

/-- The closed half-space of `𝔥` cut out by the points `p` with orientation `pos`:
the points `x` with `0 ≤ ± det [p₁ | … | p_{n-2} | x | (1,…,1)]`. -/
def halfSpace (n : ℕ) (p : Fin (n - 2) → H n) (pos : Bool) : Set (H n) :=
  {x | 0 ≤ (if pos then (1 : ℝ) else -1) * (detMat n p x).det}

/-- Integer polytopal cones: half-spaces through `n - 2` points of `Λ` (and the origin), closed
under finite intersections and unions. -/
inductive IsIntPolyCone (n : ℕ) : Set (H n) → Prop
  | half (p : Fin (n - 2) → H n) (hp : ∀ i, p i ∈ Lam n) (pos : Bool) :
      IsIntPolyCone n (halfSpace n p pos)
  | inter {C D : Set (H n)} : IsIntPolyCone n C → IsIntPolyCone n D → IsIntPolyCone n (C ∩ D)
  | union {C D : Set (H n)} : IsIntPolyCone n C → IsIntPolyCone n D → IsIntPolyCone n (C ∪ D)

/-- The solid angle measure `|C| = Vol(C ∩ B) / Vol(B)`, `B` the unit ball of `𝔥`. -/
noncomputable def solidAngle (n : ℕ) (C : Set (H n)) : ℝ :=
  (volume (C ∩ Metric.ball (0 : H n) 1)).toReal / (volume (Metric.ball (0 : H n) 1)).toReal

/-- The asker's question: is the solid angle measure of every integer polytopal cone
rational? -/
theorem main : ∀ n ≥ 2, ∀ C : Set (H n), IsIntPolyCone n C → ∃ q : ℚ, solidAngle n C = q := by
  sorry

end OMA.S_mo_83168
