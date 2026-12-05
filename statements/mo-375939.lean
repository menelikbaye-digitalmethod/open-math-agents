import Mathlib

/-!
# Expected number of new edges in the convex hull of two scaled Gaussian random polygons

Source: https://mathoverflow.net/questions/375939

Credit: Sudharsan Rajendiran

Question 1 of the post: let `P` and `Q` be Gaussian random polygons (convex hulls of
`n`, respectively `m`, independent standard Gaussian points of the plane) of fixed sizes,
and let `a, b` be half-normal (absolute values of standard Gaussians), everything
independent. Let `N(aP, bQ)` be the number of new edges of the convex hull of
`aP ∪ bQ`, i.e. edges of the hull that are edges of neither `aP` nor `bQ`. The asker
asks to show `E N(aP, bQ) < 10`, the point being that the bound does not depend on the
sizes. We state this claim (no answer has been posted).

Formalization conventions.
* Points of the plane are `ℝ × ℝ`; the vertices of `P` are `X : Fin n → ℝ × ℝ`, those of
  `Q` are `Y : Fin m → ℝ × ℝ`, all coordinates i.i.d. standard Gaussian; `a = |s|`,
  `b = |t|` with `s, t` standard Gaussian.
* Almost surely the `n + m` scaled points are in general position. Then an edge of the
  hull of `aP ∪ bQ` with both endpoints among the vertices of `aP` is an edge of `aP`
  (similarly for `bQ`), so the new edges are exactly the pairs `(i, j)` such that all
  other scaled points lie strictly on one side of the line through `a X i` and `b Y j`.
  `newEdges` counts these pairs; it agrees with `N` off a null set, so the expectation
  (taken as a lower Lebesgue integral in `ℝ≥0∞`) is the same.
* We take sizes `n, m ≥ 2` (the post also considers size-2 polygons, i.e. segments).
-/

namespace OMA.S_mo_375939

open MeasureTheory ProbabilityTheory

/-- Signed area (cross product) test: positive iff `w` lies to the left of the directed line `u → v`. -/
def cross (u v w : ℝ × ℝ) : ℝ :=
  (v.1 - u.1) * (w.2 - u.2) - (v.2 - u.2) * (w.1 - u.1)

/-- Scaling of a point of the plane by a real factor. -/
def scale (c : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (c * p.1, c * p.2)

/-- The pair `(i, j)` spans a new hull edge of `A ∪ B`: every other point is strictly on one side. -/
abbrev IsNewEdge {n m : ℕ} (A : Fin n → ℝ × ℝ) (B : Fin m → ℝ × ℝ) (i : Fin n) (j : Fin m) : Prop :=
  ((∀ k, k ≠ i → 0 < cross (A i) (B j) (A k)) ∧ (∀ l, l ≠ j → 0 < cross (A i) (B j) (B l))) ∨
  ((∀ k, k ≠ i → cross (A i) (B j) (A k) < 0) ∧ (∀ l, l ≠ j → cross (A i) (B j) (B l) < 0))

open Classical in
/-- Number of new edges of the convex hull of `aP ∪ bQ` for the sample `(X, Y, s, t)`, with `a = |s|`, `b = |t|`. -/
noncomputable def newEdges {n m : ℕ} (ω : (Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) : ℕ :=
  ((Finset.univ : Finset (Fin n × Fin m)).filter fun ij =>
    IsNewEdge (fun k => scale |ω.2.2.1| (ω.1 k)) (fun l => scale |ω.2.2.2| (ω.2.1 l)) ij.1 ij.2).card

/-- The standard Gaussian measure on the plane. -/
noncomputable def gauss2 : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

/-- Joint law: `n` and `m` i.i.d. planar standard Gaussian points and two independent standard Gaussians. -/
noncomputable def law (n m : ℕ) : Measure ((Fin n → ℝ × ℝ) × (Fin m → ℝ × ℝ) × ℝ × ℝ) :=
  (Measure.pi fun _ : Fin n => gauss2).prod
    ((Measure.pi fun _ : Fin m => gauss2).prod ((gaussianReal 0 1).prod (gaussianReal 0 1)))

theorem main :
    ∀ n m : ℕ, 2 ≤ n → 2 ≤ m →
      ∫⁻ ω, ((newEdges ω : ℕ) : ENNReal) ∂(law n m) < 10 := by
  sorry

end OMA.S_mo_375939
